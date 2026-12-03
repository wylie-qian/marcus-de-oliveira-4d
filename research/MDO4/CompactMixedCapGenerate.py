"""Render row 22 using exact small-denominator physical cost certificates."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
import json
from math import lcm
from pathlib import Path

from IsoclinicGlobal import require
from MixedCapData import HERE, change_coordinates, delta_expand, high_chart, load_inputs, remainder, slice_at, sources
from MixedCapHighData import FACES, scalar as high_scalar, sign
from MixedCapLowData import scalar as low_scalar


def call(name, *args):
    return '(' + ' '.join((name, *args)) + ')'


def add(p, q):
    return call('Expr.add', p, q)


def mul(p, q):
    return call('Expr.mul', p, q)


def sub(p, q):
    return call('sub', p, q)


def generator(name, high):
    a,t,c,d,e,f = map(lambda i: call('coordinate', str(i)), range(6))
    one,zero = '(constant 1)','(constant 0)'
    if not high:
        f = zero
    delta = add(one,mul(a,t))
    if name in FACES:
        assert high
        return call('Expr.table',call('SectionEmbedding.liftTable','keepFirst','MixedCapCosts.'+FACES[name][0]))
    if name == 'cap':
        return sub(delta,mul(t,c))
    if name.startswith('square'):
        u,v = map(int,name[-2:])
        coords = [a,c,d,e,f,one]
        if name[6]=='B':
            assert u==0
            diff=sub(t,mul(delta,coords[v]))
        else:
            diff=sub(coords[u],coords[v])
        return call('power',diff,'2')
    if name.startswith('DCF'):
        return call('jointExpr',a,{'DCF_C':c,'DCF_D':d,'DCF_merged':add(c,d)}[name],e)
    group,kind=name.rsplit('_',1)
    if group=='CFF_B':
        assert high and kind in ('delta','psi')
        return call('liftedCrossed' if kind=='delta' else 'liftedSpectral',c,f,e,delta,t)
    a,f,g={'CCF':(e,c,d),'CFF':(c,e,f),'CCF_CD':(e,c,add(d,a)),'CCF_DC':(e,d,add(c,a)),
           'CFF_A':(c,e,add(f,a))}[group]
    if kind=='delta':
        return call('crossedExpr',a,f,g)
    if kind=='psi':
        return call('spectralExpr',a,f,g)
    assert kind=='weightedPsi'
    return call('weightedSpectral',a,f,g)


GENERATORS = '''import MDO4.MixedCapParameters
import MDO4.CompactCoefficientExpressions

/-! Compute the generators from the actual three-term budget functions. -/
namespace OMA.MDO4.CompactMixedCapGenerators

open SectionExpression (Expr)
open SectionPolynomial (Term value)
open MixedCapCosts (FirstSigns SecondSigns spectral_nonneg weighted_spectral_nonneg)
open MixedCapParameters (firstPoint secondPoint keepFirst)
open FiveChamberCertificate (constant coordinate sub constant_value coordinate_value sub_value)
open FiveChamberCoordinates (power power_value)
open FiveChamberCosts (crossed joint)
open FiveFractionalBudget (spectralDff)

variable {s : ℕ}

private def jointExpr (a f g : Expr s) := sub (.add f g) (.mul (.mul a f) g)

private def crossedExpr (a f g : Expr s) : Expr s :=
  .add (.mul (.add (constant 1) f) (.add (constant 1) g)) (.mul a (sub (constant 1) (.mul f g)))

private def spectralExpr (a f g : Expr s) : Expr s :=
  .add (.add (.mul (.add (.add (.mul a a) a) (constant 1)) (.add f g)) (.add a (constant 1)))
    (.mul (.mul (sub (.add (constant 1) a) (.mul (.mul (constant 2) a) a)) f) g)

private def weightedSpectral (a f g : Expr s) : Expr s :=
  .mul (.mul (.add (constant 1) f) (.add (constant 1) g)) (spectralExpr a f g)

private def liftedCrossed (a f g u t : Expr s) : Expr s :=
  .add (.mul (.add (constant 1) f) (.add (.mul u (.add (constant 1) g)) t))
    (.mul a (sub (.mul u (sub (constant 1) (.mul f g))) (.mul t f)))

private def liftedSpectral (a f g u t : Expr s) : Expr s :=
  .add (.add (.mul (.add (.add (.mul a a) a) (constant 1)) (.add (.mul u (.add f g)) t))
    (.mul (.add a (constant 1)) u))
    (.mul (.mul (sub (.add (constant 1) a) (.mul (.mul (constant 2) a) a)) f) (.add (.mul u g) t))

private theorem joint_value (p : Fin s → ℝ) (a f g : Expr s) :
    (jointExpr a f g).value p = joint (a.value p) (f.value p) (g.value p) := by
  simp [jointExpr, joint, Expr.value]

private theorem crossed_value (p : Fin s → ℝ) (a f g : Expr s) :
    (crossedExpr a f g).value p = crossed (a.value p) (f.value p) (g.value p) := by
  simp [crossedExpr, crossed, sub_value, Expr.value]

private theorem spectral_value (p : Fin s → ℝ) (a f g : Expr s) :
    (spectralExpr a f g).value p = spectralDff (a.value p) (f.value p) (g.value p) := by
  simp [spectralExpr, spectralDff, sub_value, Expr.value]
  ring

private theorem weighted_value (p : Fin s → ℝ) (a f g : Expr s) :
    (weightedSpectral a f g).value p =
      (1+f.value p)*(1+g.value p)*spectralDff (a.value p) (f.value p) (g.value p) := by
  simp [weightedSpectral, spectral_value, Expr.value]

private theorem lifted_crossed_value (p : Fin s → ℝ) (a f g u t : Expr s) (b : ℝ)
    (h : u.value p*b=t.value p) :
    (liftedCrossed a f g u t).value p = u.value p * crossed (a.value p) (f.value p) (g.value p+b) := by
  simp [liftedCrossed, crossed, Expr.value, sub_value, ← h]
  ring

private theorem lifted_spectral_value (p : Fin s → ℝ) (a f g u t : Expr s) (b : ℝ)
    (h : u.value p*b=t.value p) :
    (liftedSpectral a f g u t).value p = u.value p * spectralDff (a.value p) (f.value p) (g.value p+b) := by
  simp [liftedSpectral, spectralDff, Expr.value, sub_value, ← h]
  ring
'''


FAST_HIGH = '''private def forceInt {α : Type*} (x : ℤ) (f : ℤ → α) : α :=
  match x with
  | .ofNat n => f (.ofNat n)
  | .negSucc n => f (.negSucc n)

private theorem forceInt_eq {α : Type*} (x : ℤ) (f : ℤ → α) : forceInt x f = f x := by
  cases x <;> rfl

private def conic {k : ℕ} (c : HighCapCone.Certificate k) (g : Fin k → List (SectionPolynomial.Term 6)) :
    List (Fin k × List ℕ) → SectionExpression.Expr 6
  | [] => FiveChamberCertificate.constant 0
  | (j,l) :: rest => .add (.mul (.table (ProjectiveSection.natTable c.radix l)) (HighCapCone.costExpr c g j))
      (conic c g rest)

private def cached (C : LaurentSection.Chart 6 6 8) (d : Fin 4 → ℕ) :=
  fun (q : List (SectionPolynomial.Term 6)) (z : Fin 6 → ℤ) =>
    LaurentFastValue.evaluateWithCaps C (HighCapCone.powers d) q ![2,4,2,3,2,2,7,5] z

private def conicFast {k : ℕ} (c : HighCapCone.Certificate k) (g : Fin k → List (SectionPolynomial.Term 6))
    (z : Fin 6 → ℤ) : List (Fin k × List ℕ) → ℤ → ℤ
  | [], a => a
  | (j,l) :: rest, a => forceInt
      (a + SectionPolynomial.value z (ProjectiveSection.natTable c.radix l) *
        cached enlarged (c.costPowers j) (g j) z) (conicFast c g z rest)

private theorem conicFast_eq {k : ℕ} (c : HighCapCone.Certificate k) (g : Fin k → List (SectionPolynomial.Term 6))
    (z : Fin 6 → ℤ) (l : List (Fin k × List ℕ)) (a : ℤ) :
    conicFast c g z l a = a+(conic c g l).value z := by
  induction l generalizing a with
  | nil => simp [conicFast,conic]
  | cons t l ih =>
    rcases t with ⟨j,l'⟩
    simp only [conicFast,forceInt_eq,ih,conic,SectionExpression.Expr.value,cached,
      LaurentFastValue.evaluateWithCaps_eq, HighCapCone.costExpr, add_assoc]

private def fast (z : Fin 6 → ℤ) : ℤ :=
  (cert.multiplier : ℤ) * cached original cert.targetPowers (terms 22) z -
    ((cert.multiplier : ℤ) * (z 1 * z 1) + conicFast cert high z cert.weights 0)

private theorem fast_eq (z : Fin 6 → ℤ) :
    fast z = (HighCapCone.residual cert (terms 22) high).value z := by
  unfold fast HighCapCone.residual
  rw [conicFast_eq,zero_add]
  simp only [FiveChamberCertificate.sub_value,SectionExpression.Expr.value,
    FiveChamberCertificate.coordinate_value,FiveChamberCertificate.constant_value,cached,
    LaurentFastValue.evaluateWithCaps_eq,Int.cast_natCast]
  rfl

private theorem checkedFast : SectionExpression.checkNonnegativeAtWith box width
    (HighCapCone.residual cert (terms 22) high) fast = true := by
  simp only [SectionExpression.checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem checked : SectionExpression.checkNonnegativeAt box width
    (HighCapCone.residual cert (terms 22) high) = true := by
  simpa only [SectionExpression.checkNonnegativeAtWith,SectionExpression.checkNonnegativeAt,
    funext fast_eq] using checkedFast

'''


def gen_part(names, high):
    name='high' if high else 'low'
    n=6 if high else 5
    out=[f'private def {name}Expr : Fin {len(names)} → Expr {n} :=',
         '  !['+',\n    '.join(generator(k,high) for k in names)+']','',
         f'def {name} (j : Fin {len(names)}) : List (Term {n}) := CompactCoefficientExpressions.terms ({name}Expr j)','']
    if high:
        out += [f'theorem high_nonneg (p : Fin 6 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : FirstSigns (firstPoint p))',
                '    (hs2 : SecondSigns (secondPoint (p 1/(1+p 0*p 1)) p))',
                f'    (j : Fin {len(names)}) : 0 ≤ value p (high j) := by',
                '  have hd : 0 < 1+p 0*p 1 := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hp 0) (hp 1))',
                '  have hb : (1+p 0*p 1)*(p 1/(1+p 0*p 1)) = p 1 := by',
                "    rw [mul_comm,div_mul_cancel₀ _ hd.ne']",
                '  have he : p ∘ keepFirst = firstPoint p := by','    funext i','    fin_cases i <;> rfl']
    else:
        out += [f'theorem low_nonneg (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)',
                '    (h : FirstSigns ![x 0,x 2,x 3,x 4,0]) (hcap : 0 ≤ 1+x 0*x 1-x 1*x 2)',
                f'    (j : Fin {len(names)}) : 0 ≤ value x (low j) := by']
    out += [f'  rw [{name},CompactCoefficientExpressions.value_terms]',
            f"  fin_cases j <;> simp only [{name}Expr,Matrix.cons_val_zero',Matrix.cons_val_succ',"]
    if high:
        out += ['    crossed_value,spectral_value,weighted_value,Expr.value,coordinate_value]']
    else:
        out += ['    joint_value,crossed_value,spectral_value,weighted_value,Expr.value,',
                '    power_value,coordinate_value,sub_value,constant_value,Int.cast_one,Int.cast_zero]']
    for k in names:
        proof=(high_scalar(k)[1] if k not in FACES else None) if high else low_scalar(k)[1]
        if k in FACES:
            out += [f'  · rw [SectionEmbedding.value_lift keepFirst keepFirst.injective,he]',f'    exact hs.{FACES[k][1]}.le']
        elif k.startswith('CFF_B_'):
            ident='lifted_crossed_value' if k.endswith('_delta') else 'lifted_spectral_value'
            out += [f'  · rw [{ident} _ _ _ _ _ _ (p 1/(1+p 0*p 1))',
                    '      (by simpa only [coordinate_value,Expr.value,constant_value,Int.cast_one] using hb)]',
                    f'    simpa only [coordinate_value,Expr.value,constant_value,Int.cast_one] using! {proof}']
        else:
            out.append(f'  · exact {proof}')
    return '\n'.join(out)


def weights(data):
    denominator=lcm(*(Fraction(w).denominator for _,_,w in data))
    radix=1+max(max(p) for _,p,_ in data)
    out=defaultdict(list)
    for name,p,w in data:
        w=Fraction(w)*denominator
        require(w.denominator==1 and w>0,'Invalid positive weight')
        out[name].append(w.numerator*radix**len(p)+sum(e*radix**i for i,e in enumerate(p)))
    return denominator,radix,out


def low_data(q, raw, data, names):
    n=len(names)
    out=['import MDO4.CompactMixedCapLowCore','import MDO4.CompactMixedCapGenerators','',
         '/-! Integer multipliers for the four low-cap coefficient checks. -/',
         'namespace OMA.MDO4.CompactMixedCapLowData','',
         'open SectionPolynomial (Term value)',
         'open SectionExpression (Expr)',
         'open CompactMixedCapLowCore (Certificate slice numerator residual)',
         'open CompactMixedCapGenerators (low)','',
         'def original (r : Fin 2) : List (Term 5) := slice (r.val+1) (SixSectionData.terms 22)','',
         'private def D (r : Fin 2) : ℕ := if r=0 then 6 else 5',
         'private def p (r : Fin 2) := numerator (D r) (original r)','',
         'set_option maxRecDepth 28000','set_option maxHeartbeats 0','']
    configs={}
    for k in (1,2):
        p=delta_expand(slice_at(q,k),range(1,5))
        for label,h in [('smallE',False),('largeE',True)]:
            transform=lambda p: change_coordinates(p,list(range(5)),('lower' if h else 'upper',4,1))
            ws=data[f'{label}{k}']
            controls={name:transform(slice_at(raw[name],0)) for name,_,_ in ws}
            r=remainder(transform(p),controls,ws)
            D,radix,groups=weights(ws)
            configs[k,h]=(D,radix,[(names.index(name),ns) for name,ns in sorted(groups.items())])
            print(label,k,D,radix,len(ws),len(r))
    out += [f'private def c (r : Fin 2) (upper : Bool) : Certificate {n} :=']
    for k,h in [(1,True),(1,False),(2,True),(2,False)]:
        den,radix,groups=configs[k,h]
        prefix='  if r = 0 then\n    if upper then ' if k==1 and h else None
        prefix=prefix or ('    else ' if k==1 else '  else\n    if upper then ' if h else '    else ')
        out.append(prefix+f'⟨{den}, {radix}, ['+',\n      '.join(f'({i}, {l})' for i,l in groups)+']⟩')
    out += ['','private def box : Fin 5 → ℕ := ![7,6,3,3,2]',
            'private theorem checked (r : Fin 2) (upper : Bool) : SectionExpression.checkNonnegativeAt',
            '    box 18 (residual upper 4 low (p r) (c r upper)) = true := by',
            '  fin_cases r <;> cases upper <;> decide +kernel','',
            'private def donor (r : Fin 2) (_ : Fin 1) : Expr 5 := .table (p r)',
            'private def one : List (Term 5 × Fin 1) := [(⟨1,fun _ => 0⟩,0)]','',
            'private theorem compressed (r : Fin 2) :',
            '    PrincipalNumerator.check 7 (D r) 1 (original r) [] (donor r) one = true := by',
            '  fin_cases r <;> decide +kernel','',
            'theorem nonneg (r : Fin 2) (x z : Fin 5 → ℝ) (u : ℝ)',
            '    (h : PrincipalNumerator.Coordinates x z u) (hz : ∀ j, 0 ≤ z j)',
            '    (hg : ∀ j, 0 ≤ value z (low j)) : 0 ≤ value x (original r) := by',
            '  have hm (upper : Bool) : 0 < (c r upper).scale := by',
            '    fin_cases r <;> cases upper <;> decide',
            '  have hp := CompactMixedCapLowCore.nonneg 4 low (p r) (c r) (fun _ => box) (fun _ => 18)',
            '    hm (checked r) z hz hg',
            '  exact PrincipalNumerator.nonneg_of_check 7 (D r) 1 _ _ _ _ (compressed r) x z u h hz (fun _ => hp)',
            '', 'end OMA.MDO4.CompactMixedCapLowData','']
    return '\n'.join(out)


def render(dest, input_file):
    tables=load_inputs()[0]
    q=tables[6][22][1]
    raw=sources(tables,q)
    data=json.loads(input_file.read_text(encoding='utf8'))
    require(set(data)=={'smallE1','smallE2','largeE1','largeE2','high'}, 'Expected the five row 22 checks')
    low_names=sorted({name for label in ('smallE1','smallE2','largeE1','largeE2') for name,_,_ in data[label]})
    high_names=sorted({name for name,_,_ in data['high']})
    high=sign(high_names,raw,q,data['high']).replace('MixedCapHighGenerators','CompactMixedCapGenerators')
    high=high.replace('(generator)','(high)').replace('generator','high').replace('namespace OMA.MDO4.MixedCapHigh','namespace OMA.MDO4.CompactMixedCapHigh').replace('end OMA.MDO4.MixedCapHigh','end OMA.MDO4.CompactMixedCapHigh')
    high=high.replace('CompactMixedCapGenerators.nonneg','CompactMixedCapGenerators.high_nonneg')
    high='import MDO4.LaurentFastValue\n'+high[:high.index('private theorem checked :')]+FAST_HIGH+high[high.index('theorem evaluate_pos_of_high'):]
    gen='\n\n'.join((GENERATORS,gen_part(low_names,False),gen_part(high_names,True),'end OMA.MDO4.CompactMixedCapGenerators\n'))
    low = low_data(q,raw,data,low_names)
    dest.mkdir(parents=True,exist_ok=True)
    for name,source in [('CompactMixedCapGenerators',gen),('CompactMixedCapHigh',high),('CompactMixedCapLowData',low)]:
        (dest/(name+'.lean')).write_text(source,encoding='utf8',newline='\n')


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('destination',type=Path)
    parser.add_argument('--weights',type=Path,default=HERE/'mixed-cap-compact-weights.json')
    args=parser.parse_args()
    render(args.destination,args.weights)

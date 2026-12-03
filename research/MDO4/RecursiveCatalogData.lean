import MDO4.RecursiveSectionCatalog
import MDO4.ThreeAxisBudget
import MDO4.NineMaximizers
import MDO4.CompactFiveSigns

/-! Common verified lists of reconstructed section divisors. -/

namespace OMA.MDO4.RecursiveCatalogData

open RecursiveSectionCatalog
open RecursiveSectionProgram (Prefix table repeated)
open SectionFactorBudget (PositiveOnBudget)

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def initial3 (j : Fin 16) : Prefix 3 :=
  match j.val with
  | 1 => repeated 2 (table [(1,0),(1,1)]) ++ repeated 1 (table [(1,0),(1,4)]) ++ repeated 1 (table [(1,0),(1,16)])
  | 2 => repeated 2 (table [(1,0),(1,1)]) ++ repeated 1 (table [(1,0),(1,4)]) ++ repeated 1 (table [(1,0),(1,16)])
  | 3 => repeated 1 (table [(1,0),(1,1)]) ++ repeated 1 (table [(1,0),(1,4)])
  | 8 => repeated 1 (table [(1,0),(1,1),(1,4)]) ++ repeated 1 (table [(1,0),(1,4)])
  | 13 => repeated 1 (table [(1,0),(1,1)]) ++ repeated 1 (table [(1,0),(1,4)])
  | 15 => repeated 1 (table [(1,0),(1,4)]) ++ repeated 1 (table [(1,0),(1,16)]) ++ repeated 1 (table [(1,0),(1,1),(1,4),(1,16),(1,20)])
  | _ => []

private def choices3 : Fin 36 → Choice 16 :=
  ![⟨1,[4]⟩,⟨1,[0,4]⟩,⟨1,[0,1,4]⟩,⟨1,[2,4]⟩,⟨1,[0,2,4]⟩,⟨1,[3,4]⟩,⟨1,[0,3,4]⟩,⟨1,[2,3,4]⟩,⟨1,[0,2,3,4]⟩,⟨1,[0,1,2,3,4]⟩,⟨2,[0,4]⟩,⟨2,[0,1,4]⟩,⟨2,[2,4]⟩,⟨2,[0,2,4]⟩,⟨2,[3,4]⟩,⟨2,[0,3,4]⟩,⟨2,[2,3,4]⟩,⟨2,[0,2,3,4]⟩,⟨3,[2]⟩,⟨3,[0,2]⟩,⟨3,[1,2]⟩,⟨3,[0,1,2]⟩,⟨8,[2]⟩,⟨8,[0,2]⟩,⟨8,[1,2]⟩,⟨8,[0,1,2]⟩,⟨13,[2]⟩,⟨13,[0,2]⟩,⟨13,[1,2]⟩,⟨13,[0,1,2]⟩,⟨15,[0,3]⟩,⟨15,[1,3]⟩,⟨15,[0,1,3]⟩,⟨15,[2,3]⟩,⟨15,[0,2,3]⟩,⟨15,[0,1,2,3]⟩]

private theorem verify3 (i : Fin 36) :
    checkChoice TripleSectionData.terms initial3 (choices3 i) = true := by
  fin_cases i <;> decide +kernel

private def book3 : DonorBook 3 :=
  book TripleSectionData.axes TripleSectionData.terms initial3 choices3
    (fun j => (fun U => ThreeAxisBudget.evaluate_pos U j)) verify3

private def initial4 (j : Fin 40) : Prefix 4 :=
  match j.val with
  | 2 => repeated 2 (table [(1,0),(1,1)]) ++ repeated 2 (table [(1,0),(1,4)]) ++ repeated 1 (table [(1,0),(1,16)])
  | 3 => repeated 1 (table [(1,0),(1,1)]) ++ repeated 1 (table [(1,0),(1,4)]) ++ repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(-1,80)])
  | 4 => repeated 2 (table [(1,0),(1,1),(1,4)]) ++ repeated 1 (table [(1,0),(1,16)]) ++ repeated 1 (table [(1,0),(1,64)])
  | 5 => repeated 2 (table [(1,0),(1,1)]) ++ repeated 2 (table [(1,0),(1,4)]) ++ repeated 1 (table [(1,0),(1,16)]) ++ repeated 1 (table [(1,0),(1,64)])
  | 6 => repeated 1 (table [(1,0),(1,1),(1,4)])
  | 7 => repeated 1 (table [(1,0),(1,1)]) ++ repeated 2 (table [(1,0),(1,4)]) ++ repeated 1 (table [(1,0),(1,16)])
  | 8 => repeated 2 (table [(1,0),(1,1)]) ++ repeated 2 (table [(1,0),(1,4)]) ++ repeated 1 (table [(1,0),(1,16)]) ++ repeated 1 (table [(1,0),(1,64)])
  | 9 => repeated 1 (table [(1,0),(1,1)]) ++ repeated 2 (table [(1,0),(1,4)]) ++ repeated 1 (table [(1,0),(1,16)])
  | 10 => repeated 1 (table [(1,0),(1,1)]) ++ repeated 1 (table [(1,0),(1,4)]) ++ repeated 1 (table [(1,0),(1,16)])
  | 11 => repeated 1 (table [(1,0),(1,1)]) ++ repeated 1 (table [(1,0),(1,4)])
  | 14 => repeated 1 (table [(1,0),(1,4)]) ++ repeated 1 (table [(1,0),(1,16)])
  | 17 => repeated 1 (table [(1,0),(1,1),(1,16)]) ++ repeated 2 (table [(1,0),(1,4)]) ++ repeated 1 (table [(1,0),(1,16)])
  | 18 => repeated 1 (table [(1,0),(1,4)]) ++ repeated 1 (table [(1,0),(1,16)]) ++ repeated 1 (table [(1,0),(1,1),(1,4),(1,16),(1,20)])
  | 21 => repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(1,16)])
  | 25 => repeated 1 (table [(1,0),(1,1),(1,16)]) ++ repeated 2 (table [(1,0),(1,4)]) ++ repeated 1 (table [(1,0),(1,16)])
  | 28 => repeated 1 (table [(1,0),(1,1)]) ++ repeated 1 (table [(1,0),(1,16)])
  | 36 => repeated 1 (table [(1,0),(1,4)]) ++ repeated 1 (table [(1,0),(1,16)]) ++ repeated 2 (table [(1,0),(1,64)]) ++ repeated 1 (table [(1,0),(1,1),(1,4),(1,16),(1,20)])
  | 37 => repeated 1 (table [(1,0),(1,16)]) ++ repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,20),(1,64),(1,80)])
  | 38 => repeated 2 (table [(1,0),(1,1)]) ++ repeated 1 (table [(1,0),(1,16)]) ++ repeated 1 (table [(1,0),(1,64)]) ++ repeated 1 (table [(1,0),(1,4),(1,16),(1,64),(1,80)])
  | _ => []

private def choices4 : Fin 86 → Choice 40 :=
  ![⟨2,[2,5]⟩,⟨2,[0,2,5]⟩,⟨2,[0,2,4,5]⟩,⟨2,[0,1,2,4,5]⟩,⟨2,[0,2,3,4,5]⟩,⟨2,[0,1,2,3,4,5]⟩,⟨3,[2]⟩,⟨4,[0,4]⟩,⟨4,[0,2,4]⟩,⟨4,[0,3,4]⟩,⟨4,[0,2,3,4]⟩,⟨5,[0,2,6]⟩,⟨5,[0,2,4,6]⟩,⟨6,[1]⟩,⟨6,[0,1]⟩,⟨7,[4]⟩,⟨7,[0,1,4]⟩,⟨8,[0,1,2,6]⟩,⟨8,[0,2,5,6]⟩,⟨8,[0,1,2,5,6]⟩,⟨8,[0,2,3,5,6]⟩,⟨9,[1,4]⟩,⟨9,[0,1,4]⟩,⟨9,[0,1,2,4]⟩,⟨9,[0,1,3,4]⟩,⟨10,[3]⟩,⟨10,[0,3]⟩,⟨10,[1,3]⟩,⟨10,[0,1,3]⟩,⟨10,[2,3]⟩,⟨10,[0,2,3]⟩,⟨10,[1,2,3]⟩,⟨10,[0,1,2,3]⟩,⟨11,[2]⟩,⟨11,[0,1,2]⟩,⟨14,[2]⟩,⟨14,[0,2]⟩,⟨14,[1,2]⟩,⟨14,[0,1,2]⟩,⟨17,[4]⟩,⟨17,[0,4]⟩,⟨17,[1,4]⟩,⟨17,[0,1,4]⟩,⟨17,[1,2,4]⟩,⟨17,[0,1,2,4]⟩,⟨17,[3,4]⟩,⟨17,[0,1,3,4]⟩,⟨17,[0,1,2,3,4]⟩,⟨18,[3]⟩,⟨18,[1,3]⟩,⟨18,[2,3]⟩,⟨21,[1]⟩,⟨25,[1,4]⟩,⟨25,[0,1,4]⟩,⟨25,[1,2,4]⟩,⟨25,[0,1,2,4]⟩,⟨25,[0,1,3,4]⟩,⟨28,[2]⟩,⟨28,[0,2]⟩,⟨28,[1,2]⟩,⟨28,[0,1,2]⟩,⟨36,[5]⟩,⟨36,[0,5]⟩,⟨36,[0,1,5]⟩,⟨36,[2,5]⟩,⟨36,[0,2,5]⟩,⟨36,[1,2,5]⟩,⟨36,[2,3,5]⟩,⟨36,[0,2,3,5]⟩,⟨36,[1,2,3,5]⟩,⟨36,[0,1,2,3,5]⟩,⟨36,[0,4,5]⟩,⟨36,[1,4,5]⟩,⟨36,[0,1,4,5]⟩,⟨36,[2,4,5]⟩,⟨36,[0,2,4,5]⟩,⟨36,[1,2,4,5]⟩,⟨36,[0,1,2,4,5]⟩,⟨36,[2,3,4,5]⟩,⟨37,[2]⟩,⟨37,[0,2]⟩,⟨37,[1,2]⟩,⟨38,[0,5]⟩,⟨38,[0,1,5]⟩,⟨38,[0,3,5]⟩,⟨38,[0,4,5]⟩]

private theorem verify4 (i : Fin 86) :
    checkChoice FourSectionData.terms initial4 (choices4 i) = true := by
  fin_cases i <;> decide +kernel

private def book4 : DonorBook 4 :=
  book FourSectionData.axes FourSectionData.terms initial4 choices4
    (fun j => (fun U => NineMaximizers.evaluate_pos_table U j)) verify4

private def initial5 (j : Fin 73) : Prefix 5 :=
  match j.val with
  | 9 => repeated 1 (table [(1,0),(1,1),(1,16)]) ++ repeated 2 (table [(1,0),(1,4)])
  | 10 => repeated 1 (table [(1,0),(1,1),(1,4),(1,16),(1,20)]) ++ repeated 1 (table [(1,0),(1,4),(1,16),(1,20),(-1,320)])
  | 12 => repeated 1 (table [(1,0),(1,1),(1,16)]) ++ repeated 1 (table [(1,0),(1,4)])
  | 14 => repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(1,16)])
  | 15 => repeated 1 (table [(1,0),(1,1)]) ++ repeated 2 (table [(1,0),(1,4),(1,16)]) ++ repeated 1 (table [(1,0),(1,64)])
  | 18 => repeated 1 (table [(1,0),(1,1)])
  | 20 => repeated 1 (table [(1,0),(1,1)]) ++ repeated 1 (table [(1,0),(1,4),(1,16)])
  | 22 => repeated 1 (table [(1,0),(1,1)]) ++ repeated 2 (table [(1,0),(1,4)]) ++ repeated 2 (table [(1,0),(1,16)]) ++ repeated 1 (table [(1,0),(1,64)])
  | 23 => repeated 1 (table [(1,0),(1,64)])
  | 25 => repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,17),(1,20)])
  | 30 => repeated 1 (table [(1,0),(1,4)])
  | 31 => repeated 1 (table [(1,0),(1,1),(1,4)]) ++ repeated 1 (table [(1,0),(1,4)]) ++ repeated 2 (table [(1,0),(1,16)]) ++ repeated 2 (table [(1,0),(1,64)])
  | 33 => repeated 1 (table [(1,0),(1,16)])
  | 39 => repeated 2 (table [(1,0),(1,16)]) ++ repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(1,64)])
  | 40 => repeated 1 (table [(1,0),(1,1),(1,16)]) ++ repeated 2 (table [(1,0),(1,4),(1,64)]) ++ repeated 1 (table [(1,0),(1,16)])
  | 44 => repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,20),(1,64),(1,80)])
  | 47 => repeated 2 (table [(1,0),(1,4)]) ++ repeated 1 (table [(1,0),(1,1),(1,16),(1,17),(1,64)])
  | 53 => repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,17),(1,20),(1,64),(1,65)])
  | 56 => repeated 1 (table [(1,0),(1,64)])
  | 57 => repeated 2 (table [(1,0),(1,1)]) ++ repeated 1 (table [(1,0),(1,4),(1,64)]) ++ repeated 2 (table [(1,0),(1,16)]) ++ repeated 1 (table [(1,0),(1,64)])
  | 63 => repeated 1 (table [(1,0),(1,1),(1,4),(1,16),(1,17),(1,20),(1,64),(1,65),(1,68),(1,80),(1,81),(1,84),(1,256),(1,260),(-1,261),(1,272),(1,276),(1,320),(1,324),(1,336)]) ++ repeated 1 (table [(1,0),(1,1),(1,4),(1,16),(1,17),(1,20),(1,64),(1,65),(1,68),(1,80),(1,81),(1,84),(1,256),(1,260),(1,272),(1,276),(1,320),(1,324),(1,336)])
  | 65 => repeated 2 (table [(1,0),(1,16)]) ++ repeated 1 (table [(1,0),(1,64)]) ++ repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(1,64),(1,68),(1,256),(1,320)])
  | 67 => repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,17),(1,64),(1,80),(1,256),(1,260),(1,272),(1,320),(1,336)])
  | 68 => repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,17),(1,20),(1,21),(1,64),(1,80),(1,256),(1,260),(1,320)])
  | 69 => repeated 2 (table [(1,0),(1,1)]) ++ repeated 1 (table [(1,0),(1,64)]) ++ repeated 1 (table [(1,0),(1,4),(1,16),(1,20),(1,64),(1,80),(1,256),(1,320)])
  | 71 => repeated 1 (table [(1,0),(1,1),(1,4),(1,5),(1,16),(1,17),(1,20),(1,64),(1,80),(1,256),(1,257),(1,320)])
  | _ => []

private def choices5 : Fin 60 → Choice 73 :=
  ![⟨0,[0]⟩,⟨7,[0]⟩,⟨9,[3]⟩,⟨10,[2]⟩,⟨10,[1,2]⟩,⟨12,[2]⟩,⟨14,[1]⟩,⟨15,[0,1,4]⟩,⟨15,[0,1,3,4]⟩,⟨18,[0,1]⟩,⟨19,[0]⟩,⟨20,[2]⟩,⟨22,[1,3,6]⟩,⟨22,[0,1,3,6]⟩,⟨22,[1,2,3,6]⟩,⟨22,[0,1,2,3,6]⟩,⟨22,[1,3,4,6]⟩,⟨22,[0,1,3,4,6]⟩,⟨23,[1]⟩,⟨25,[1]⟩,⟨30,[1]⟩,⟨30,[0,1]⟩,⟨31,[6]⟩,⟨31,[0,2,6]⟩,⟨31,[0,4,6]⟩,⟨31,[0,1,4,6]⟩,⟨31,[0,2,4,6]⟩,⟨31,[0,4,5,6]⟩,⟨31,[0,1,4,5,6]⟩,⟨33,[0,1]⟩,⟨39,[3]⟩,⟨39,[0,3]⟩,⟨40,[1,4]⟩,⟨40,[0,1,4]⟩,⟨40,[1,3,4]⟩,⟨40,[0,1,3,4]⟩,⟨43,[0]⟩,⟨44,[1]⟩,⟨44,[0,1]⟩,⟨47,[0,3]⟩,⟨47,[0,2,3]⟩,⟨51,[0]⟩,⟨53,[1]⟩,⟨53,[0,1]⟩,⟨56,[1]⟩,⟨57,[0,2,3,6]⟩,⟨57,[0,1,2,3,6]⟩,⟨57,[0,2,3,4,6]⟩,⟨63,[0,1]⟩,⟨65,[0,4]⟩,⟨65,[0,1,4]⟩,⟨67,[1]⟩,⟨67,[0,1]⟩,⟨68,[1]⟩,⟨69,[0,4]⟩,⟨69,[0,1,4]⟩,⟨69,[0,1,2,4]⟩,⟨69,[0,1,3,4]⟩,⟨71,[1]⟩,⟨71,[0,1]⟩]

private theorem verify5 (i : Fin 60) :
    checkChoice FiveSectionData.terms initial5 (choices5 i) = true := by
  fin_cases i <;> decide +kernel

private def book5 : DonorBook 5 :=
  book FiveSectionData.axes FiveSectionData.terms initial5 choices5
    (fun j => (CompactFiveSigns.evaluate_pos j)) verify5

def lib : Library
  | 3 => book3
  | 4 => book4
  | 5 => book5
  | d => empty d

instance : NeZero (lib 3).count := ⟨by decide +kernel⟩

instance : NeZero (lib 4).count := ⟨by decide +kernel⟩

instance : NeZero (lib 5).count := ⟨by decide +kernel⟩

end OMA.MDO4.RecursiveCatalogData

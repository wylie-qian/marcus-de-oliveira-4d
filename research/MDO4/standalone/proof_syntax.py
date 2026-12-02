"""Express the few research abbreviations with ordinary Lean tactics and operations."""
import re


FACTORS = ("factoredPolynomial", "positiveFactor", "signedFactor", "threePrincipalsSingleton",
           "twoPrincipalsTwoPairs", "shiftedSingletons", "singletonTwoPairs", "principalTriple",
           "principalSingletonPair", "principalTwoPairs", "twoSingletonsPair")
EXPANSIONS = {
    "unfold_four_axis_factors": "simp [" + ", ".join("OMA.MDO4.FourAxisFactors." + s for s in FACTORS) + "]",
    "simplify_factors": ("simp [LaurentSection.scalarProduct, original, enlarged, factors, Expr.value, "
                         "constant_value, coordinate_value, Fin.prod_univ_succ, mul_assoc, "
                         "Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, "
                         "Matrix.cons_val_three, Matrix.cons_val_four]"),
}


def standard(body):
    has_cost_syntax = 'local infixl:65 " -ₑ "' in body
    body = re.sub(r'^(?:local )?macro "(?:unfold_four_axis_factors|simplify_factors)" : tactic =>\n'
                  r'  `\(tactic\| simp \[.*?\]\)\n', '', body, flags=re.M|re.S)
    for name, expansion in EXPANSIONS.items():
        body = re.sub(r"\b" + name + r"\b", lambda _: expansion, body)
    for op, cls, func in [("+", "Add", "Expr.add"), ("-", "Sub", "sub"), ("*", "Mul", "Expr.mul")]:
        body = re.sub(r'^local infixl:\d+ " ' + re.escape(op) + r'ₑ " => \S+',
                      f"local instance : {cls} (Expr 6) := ⟨{func}⟩", body, flags=re.M)
        body = body.replace(op + "ₑ", op)
    if has_cost_syntax:
        cutoff = "local instance : Mul (Expr 6) := ⟨Expr.mul⟩"
        body = body.replace(cutoff, cutoff + "\n\n@[local simp] private theorem cost_sub_value "
            "{R : Type*} [CommRing R] (a b : Expr 6) (x : Fin 6 → R) :\n"
            "    (a - b).value x = a.value x - b.value x := FiveChamberCertificate.sub_value a b x")
        start = body.index("namespace OMA.MDO4.SixPrincipalDFFCapCosts")
        stop = body.index("end OMA.MDO4.SixPrincipalDFFCapCosts", start)
        part = re.sub(r"(simp only \[(?:[^\]]*?,)?)sub_value,", r"\1cost_sub_value,sub_value,", body[start:stop])
        body = body[:start] + part + body[stop:]
    body = re.sub(r"^set_option Elab\.async false in\n", "", body, flags=re.M)
    body = re.sub(r"^attribute \[local irreducible\].*?\n", "", body, flags=re.M)
    body = body.replace("(continuous_part k).comp continuous_fst",
        "Continuous.comp' (g := fun u : Positive => part k u.val) (f := fun z : Positive × ℝ => z.1) "
        "(continuous_part k) continuous_fst")
    body = body.replace("(continuous_coeff j).comp (continuous_fst : Continuous (fun p : Crossed × ℝ => p.1))",
        "Continuous.comp' (g := coefficient j) (f := fun p : Crossed × ℝ => p.1) (continuous_coeff j) continuous_fst")
    body = body.replace("continuous_q.comp (continuous_const.prodMk continuous_id)",
        "Continuous.comp₂ (g := fun p : Crossed × ℝ => q p.1 p.2) (e := fun _ : ℝ => u.val) "
        "(f := id) continuous_q continuous_const continuous_id")
    body = body.replace("continuous_q.comp (continuous_subtype_val.prodMk continuous_const)",
        "Continuous.comp₂ (g := fun p : Crossed × ℝ => q p.1 p.2) (e := fun u : Low => u.val) "
        "(f := fun _ => a) continuous_q continuous_subtype_val continuous_const")
    body = body.replace("continuous_q.comp ((continuous_subtype_val.comp continuous_fst).prodMk\n"
                        "      (continuous_const.add continuous_snd))",
        "Continuous.comp₂ (g := fun p : Crossed × ℝ => q p.1 p.2) (e := fun z : High × ℝ => z.1.val) "
        "(f := fun z => 1 + z.2) continuous_q (continuous_subtype_val.comp continuous_fst) "
        "(continuous_const.add continuous_snd)")
    if "namespace OMA.MDO4.MixedPrincipalRoots" in body:
        start = body.index("namespace OMA.MDO4.MixedPrincipalRoots")
        stop = body.index("end OMA.MDO4.MixedPrincipalRoots", start)
        part = body[start:stop].replace("intermediate_value_Icc (a := (0 : ℝ)) (b := 1)",
                                        "intermediate_value_Icc (f := q u.val) (a := (0 : ℝ)) (b := 1)")
        body = body[:start] + part + body[stop:]
    for ns, names in [("MixedPrincipalRoots", ("continuous_q", "low_exists", "continuous_lowRoot", "continuous_highRoot")),
                      ("MixedPrincipalThreshold", ("continuous_threshold",))]:
        name = "OMA.MDO4." + ns
        if "namespace " + name in body:
            start = body.index("namespace " + name)
            stop = body.index("end " + name, start)
            tag = r"^((?:private )?theorem (?:" + "|".join(names) + r")\b)"
            part = re.sub(tag, r"set_option maxRecDepth 12000 in\nset_option maxHeartbeats 2000000 in\n\1",
                          body[start:stop], flags=re.M)
            body = body[:start] + part + body[stop:]
    def simp_lemmas(match):
        return "\n".join(f"@[local simp] private theorem {name.split('.')[-1]}_in_chart : "
                         f"type_of% @{name} := @{name}" for name in match[1].split())
    return re.sub(r"^attribute \[local simp\] (.+)$", simp_lemmas, body, flags=re.M)

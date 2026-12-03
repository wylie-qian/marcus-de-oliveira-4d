"""Express the few research abbreviations with ordinary Lean tactics and operations."""
from itertools import count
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

CHART_SCOPE = re.compile(r"^namespace (OMA\.MDO4\.CompactShared\d\d)\n.*?^end \1$",
                         re.M | re.S)
CHART_LIMIT = r"set_option (?:maxRecDepth|maxHeartbeats) \d+ in\n"
CHART_TESTS = re.compile(
    rf"^(?:{CHART_LIMIT})*private def test \(k : Fin 8\) := signTest a \.(?P<branch>low|middle|high) k\n\n"
    rf"(?P<checks>.*?)(?=^(?:{CHART_LIMIT})*theorem signs\b)",
    re.M | re.S,
)


def share_chart_checks(body):
    """Prove the eight coefficient signs with one finite-index proof per chart."""
    dispatch = "  · intro k\n    fin_cases k\n" + "".join(f"    · exact h{k}\n" for k in range(8))

    def rewrite(scope):
        source = scope[0]
        tests = CHART_TESTS.search(source)
        if tests is None or source.count(dispatch) != 1:
            return source
        branch = tests["branch"]
        checker = "horner_checked" if branch == "middle" else "plain_checked"
        expected = "".join(
            f"private theorem h{k} : test {k} = true := by\n"
            f"  apply {checker} a .{branch} {k} <;> decide +kernel\n\n"
            for k in range(8)
        )
        if re.sub("^" + CHART_LIMIT, "", tests["checks"], flags=re.M) != expected:
            return source
        proof = f"  · intro k\n    fin_cases k <;> apply {checker} a .{branch} <;> decide +kernel\n"
        shared = (source[:tests.start()] + source[tests.end():]).replace(dispatch, proof)
        return source if re.search(r"\b(?:test|h[0-7])\b", shared) else shared

    return CHART_SCOPE.sub(rewrite, body)


def normalize_packed_powers(body):
    if "namespace OMA.MDO4.PackedProofTables\n" not in body:
        return body
    marker = "private theorem vector_three_two "
    powers = """private theorem powers_three_bases (a b c : ℕ) :
    let f : Fin 3 → ℕ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.elim0 : Fin 0 → ℕ)))
    f 0 = a ∧ f 1 = b ∧ f 2 = c := ⟨rfl, rfl, rfl⟩

"""
    body = body.replace(marker, powers + marker)
    body = body.replace("    norm_num [terms, value, Fin.prod_univ_three,",
                        "    conv_lhs =>\n      arg 2\n      arg 2\n      cbv\n"
                        "    norm_num [value, Fin.prod_univ_three, powers_three_bases,")
    body = body.replace("norm_num [value, Fin.prod_univ_",
                        "norm_num [Int.toNat, Nat.shiftRight_eq_div_pow, value, Fin.prod_univ_")
    body = body.replace("norm_num [formulas,value,Fin.prod_univ_six,",
                        "norm_num [Int.toNat,Nat.shiftRight_eq_div_pow,formulas,value,Fin.prod_univ_six,")
    body = body.replace("norm_num [base, tailWeight, delta, joint, psi,",
                        "norm_num [Int.toNat, base, tailWeight, delta, joint, psi,")
    body = body.replace("exact mul_pos (by have := hx 5; positivity) hpos",
                        "exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (hx 5)) hpos")
    # Use the four checked remainder signs directly. Unfolding their packed
    # tables during positivity search exhausts the single-file frontend.
    body = body.replace("  fin_cases j <;> simp only [bernsteinRow] <;> positivity", """  fin_cases j <;> simp only [bernsteinRow]
  · exact hR₀
  · exact add_nonneg hR₁ (mul_nonneg (by positivity) hΨ)
  · exact add_nonneg (add_nonneg hR₂ (mul_nonneg (by positivity) hΔ)) (mul_nonneg (by positivity) hΨ)
  · exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hR₃ (mul_nonneg (by positivity) hΔ))
      (mul_nonneg (by positivity) hJ)) (mul_nonneg (by positivity) hΨ)) (by positivity)
  · exact mul_nonneg (by positivity) hbase""")
    return body.replace("private theorem bernstein_pos {a c d f u : ℝ}",
                        "set_option maxRecDepth 24000 in\nset_option maxHeartbeats 2000000 in\n"
                        "private theorem bernstein_pos {a c d f u : ℝ}")


def standard(body):
    body = share_chart_checks(normalize_packed_powers(body))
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
    simp_aliases = count()
    def simp_lemmas(match):
        return "\n".join(f"@[local simp] private theorem {name.split('.')[-1]}_in_chart_{next(simp_aliases)} : "
                         f"type_of% @{name} := @{name}" for name in match[1].split())
    return re.sub(r"^attribute \[local simp\] (.+)$", simp_lemmas, body, flags=re.M)

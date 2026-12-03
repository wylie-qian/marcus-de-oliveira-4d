import MDO4.PrincipalDenseCoded
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck
import MDO4.SectionSupportTable
import MDO4.PrincipalMiddleOrder44

/-! The original unitary cost on the specified catalog supports. -/
namespace OMA.MDO4.PrincipalMiddleProducts

open scoped BigOperators Matrix
open BudgetSymmetry (BudgetOn)
open SectionFactorBudget (PositiveOnBudget)
open SixSectionData (axes terms)
open PrincipalDenseCoded (Raw code use_budget)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

set_option maxRecDepth 140000
set_option maxHeartbeats 0

open SectionPolynomial (Term)

private def factorTable {s : ℕ} (terms : List (ℤ × ℕ)) : List (Term s) :=
  terms.map fun (c,p) => ⟨c, fun i => (p / 4^(s-1-i.val)) % 4⟩

private def multiplyTables {s : ℕ} : List (List (Term s)) → SectionExpression.Expr s
  | [] => .table [⟨1,fun _ => 0⟩]
  | p :: ps => .mul (.table p) (multiplyTables ps)

private theorem multiplyTables_value {s : ℕ} (x : Fin s → ℝ) (ps : List (List (Term s))) :
    (multiplyTables ps).value x = (ps.map (SectionPolynomial.value x)).prod := by
  induction ps with
  | nil => simp [multiplyTables, SectionExpression.Expr.value, SectionPolynomial.value]
  | cons p ps ih => simp only [multiplyTables, SectionExpression.Expr.value, List.map_cons, List.prod_cons, ih]

private theorem positive_product_of_lift {s n : ℕ} (small : Fin s ↪ Fin 13)
    (large : Fin n ↪ Fin 13) (r : Fin 24) (f : Fin s → Fin n) (hf : Function.Injective f)
    (haxes : ∀ i, ContactOrbitData.axis r (small i) = large (f i))
    (q : List (Term n)) (face : List (Term s)) (ps : List (List (Term n))) (extra : List (Term n))
    (hp : ps.all SectionSupportTable.positiveCoefficients = true)
    (hextra : extra.all (fun t => decide (0 ≤ t.coefficient)) = true)
    (hface : PositiveOnBudget small face)
    (hid : SectionExpression.check 3 (.table q)
      (.add (multiplyTables (ps ++ [SectionEmbedding.liftTable f face])) (.table extra)) = true) :
    PositiveOnBudget large q := by
  intro U x hx hcost
  have he := SectionExpression.value_eq_of_check 3 _ _ hid x
  change SectionPolynomial.value x q =
    (multiplyTables (ps ++ [SectionEmbedding.liftTable f face])).value x + SectionPolynomial.value x extra at he
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial, he, multiplyTables_value]
  apply add_pos_of_pos_of_nonneg _ (SectionPolynomial.value_nonneg x hx extra
    (fun t ht => of_decide_eq_true (List.all_eq_true.mp hextra t ht)))
  apply List.prod_pos
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
  rcases List.mem_append.mp ht with h | h
  · simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using
      SectionSupportTable.positive_of_coefficients t (List.all_eq_true.mp hp t h) x hx
  · obtain rfl := List.mem_singleton.mp h
    simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using
      SectionEmbedding.positive_lift r small large f hf haxes face hface U x hx hcost

private def face31 : List (Term 5) := factorTable [(1,0),(1,1),(1,4),(1,16),(1,17),(1,20),(1,64),(1,65),(1,68),(1,80),(1,81),(1,84),(1,256),(1,257),(1,260),(-1,261),(1,272),(1,273),(1,276),(1,320),(1,321),(1,324),(1,513)]

private theorem face31_pos : PositiveOnBudget (FiveSectionData.axes 31) face31 :=
  SectionFactorBudget.positive_factor _ (FiveSectionData.terms 31) _ (factorTable [(1,0),(1,1),(2,4),(1,5),(1,8),(2,16),(2,17),(4,20),(2,21),(2,24),(1,32),(1,33),(2,36),(1,37),(1,40),(2,64),(2,65),(4,68),(2,69),(2,72),(4,80),(4,81),(8,84),(4,85),(4,88),(2,96),(2,97),(4,100),(2,101),(2,104),(1,128),(1,129),(2,132),(1,133),(1,136),(2,144),(2,145),(4,148),(2,149),(2,152),(1,160),(1,161),(2,164),(1,165),(1,168)])
    PrincipalMiddleFactorSigns.row31_pos (by decide +kernel) (by decide +kernel)

private def face44 : List (Term 5) := factorTable [(1,0),(1,1),(1,4),(1,5),(2,16),(1,17),(2,20),(1,21),(1,32),(1,36),(2,64),(1,65),(1,68),(1,69),(4,80),(2,84),(2,96),(-1,97),(1,100),(-1,101),(1,128),(1,133),(2,144),(-1,145),(1,149),(1,160),(-1,161),(1,256),(1,257),(1,260),(1,261),(2,272),(1,273),(2,276),(1,277),(1,288),(1,292),(2,320),(1,321),(-1,325),(4,336),(1,337),(1,340),(-1,341),(2,352),(1,356),(1,384),(-1,388),(2,400),(-1,404),(1,416),(1,516),(1,517),(1,532),(1,580),(1,596)]

private theorem face44_pos : PositiveOnBudget (FiveSectionData.axes 44) face44 :=
  SectionFactorBudget.positive_factor _ (FiveSectionData.terms 44) _ (factorTable [(1,0),(1,1),(1,4),(1,5),(1,16),(1,20),(1,64),(1,80)])
    PrincipalMiddleFactorSigns.Order44.row44_pos (by decide +kernel) (by decide +kernel)

private def face17 : List (Term 4) := factorTable [(1,0),(1,1),(1,4),(1,5),(1,16),(1,20),(1,64),(1,65),(1,68),(1,69),(1,80),(-1,81),(1,84),(1,129)]

private theorem face17_pos : PositiveOnBudget (FourSectionData.axes 17) face17 :=
  SectionFactorBudget.positive_factor _ (FourSectionData.terms 17) _ (factorTable [(1,0),(1,1),(2,4),(2,5),(1,8),(1,9),(2,16),(1,17),(4,20),(2,21),(2,24),(1,25),(1,32),(2,36),(1,40)])
    PrincipalMiddleFactorSigns.row17_pos (by decide +kernel) (by decide +kernel)

private theorem row51_pos : PositiveOnBudget (axes 51) (terms 51) :=
  positive_product_of_lift (FiveSectionData.axes 31) (axes 51) 0 ![0,1,2,3,5]
    (by decide +kernel) (by decide +kernel) (terms 51) face31
    [factorTable [(1,0),(1,1),(1,16)],
    factorTable [(1,0),(1,4),(1,256)],
    factorTable [(1,0),(1,4),(1,256)],
    factorTable [(1,0),(1,16)],
    factorTable [(1,0),(1,64)],
    factorTable [(1,0),(1,64)]] (factorTable []) (by decide +kernel) (by decide +kernel) face31_pos (by decide +kernel)

private theorem row55_pos : PositiveOnBudget (axes 55) (terms 55) :=
  positive_product_of_lift (FiveSectionData.axes 44) (axes 55) 17 ![0,3,2,5,4]
    (by decide +kernel) (by decide +kernel) (terms 55) face44
    [factorTable [(1,0),(1,256)],
    factorTable [(1,0),(1,256)],
    factorTable [(1,0),(1,1),(1,4),(1,5),(1,16),(1,64),(1,65),(1,80)]] (factorTable [(1,256),(2,257),(1,258),(2,260),(4,261),(2,262),(1,264),(2,265),(1,266),(3,272),(4,273),(1,274),(4,276),(6,277),(2,278),(1,280),(2,281),(1,282),(3,288),(2,289),(2,292),(2,293),(1,304),(3,320),(6,321),(3,322),(4,324),(8,325),(4,326),(1,328),(2,329),(1,330),(9,336),(12,337),(3,338),(8,340),(12,341),(4,342),(1,344),(2,345),(1,346),(9,352),(6,353),(4,356),(4,357),(3,368),(3,384),(6,385),(3,386),(2,388),(4,389),(2,390),(9,400),(12,401),(3,402),(4,404),(6,405),(2,406),(9,416),(6,417),(2,420),(2,421),(3,432),(1,448),(2,449),(1,450),(3,464),(4,465),(1,466),(3,480),(2,481),(1,496),(2,512),(4,513),(2,514),(4,516),(8,517),(4,518),(2,520),(4,521),(2,522),(6,528),(8,529),(2,530),(8,532),(12,533),(4,534),(2,536),(4,537),(2,538),(6,544),(4,545),(4,548),(4,549),(2,560),(6,576),(12,577),(6,578),(8,580),(16,581),(8,582),(2,584),(4,585),(2,586),(18,592),(24,593),(6,594),(16,596),(24,597),(8,598),(2,600),(4,601),(2,602),(18,608),(12,609),(8,612),(8,613),(6,624),(6,640),(12,641),(6,642),(4,644),(8,645),(4,646),(18,656),(24,657),(6,658),(8,660),(12,661),(4,662),(18,672),(12,673),(4,676),(4,677),(6,688),(2,704),(4,705),(2,706),(6,720),(8,721),(2,722),(6,736),(4,737),(2,752),(1,768),(2,769),(1,770),(2,772),(4,773),(2,774),(1,776),(2,777),(1,778),(3,784),(4,785),(1,786),(4,788),(6,789),(2,790),(1,792),(2,793),(1,794),(3,800),(2,801),(2,804),(2,805),(1,816),(3,832),(6,833),(3,834),(4,836),(8,837),(4,838),(1,840),(2,841),(1,842),(9,848),(12,849),(3,850),(8,852),(12,853),(4,854),(1,856),(2,857),(1,858),(9,864),(6,865),(4,868),(4,869),(3,880),(3,896),(6,897),(3,898),(2,900),(4,901),(2,902),(9,912),(12,913),(3,914),(4,916),(6,917),(2,918),(9,928),(6,929),(2,932),(2,933),(3,944),(1,960),(2,961),(1,962),(3,976),(4,977),(1,978),(3,992),(2,993),(1,1008),(1,1280),(2,1281),(1,1282),(2,1284),(4,1285),(2,1286),(1,1288),(2,1289),(1,1290),(3,1296),(4,1297),(1,1298),(4,1300),(6,1301),(2,1302),(1,1304),(2,1305),(1,1306),(3,1312),(2,1313),(2,1316),(2,1317),(1,1328),(2,1344),(4,1345),(2,1346),(2,1348),(4,1349),(2,1350),(6,1360),(8,1361),(2,1362),(4,1364),(6,1365),(2,1366),(6,1376),(4,1377),(2,1380),(2,1381),(2,1392),(1,1408),(2,1409),(1,1410),(3,1424),(4,1425),(1,1426),(3,1440),(2,1441),(1,1456),(2,1536),(4,1537),(2,1538),(4,1540),(8,1541),(4,1542),(2,1544),(4,1545),(2,1546),(6,1552),(8,1553),(2,1554),(8,1556),(12,1557),(4,1558),(2,1560),(4,1561),(2,1562),(6,1568),(4,1569),(4,1572),(4,1573),(2,1584),(4,1600),(8,1601),(4,1602),(4,1604),(8,1605),(4,1606),(12,1616),(16,1617),(4,1618),(8,1620),(12,1621),(4,1622),(12,1632),(8,1633),(4,1636),(4,1637),(4,1648),(2,1664),(4,1665),(2,1666),(6,1680),(8,1681),(2,1682),(6,1696),(4,1697),(2,1712),(1,1792),(2,1793),(1,1794),(2,1796),(4,1797),(2,1798),(1,1800),(2,1801),(1,1802),(3,1808),(4,1809),(1,1810),(4,1812),(6,1813),(2,1814),(1,1816),(2,1817),(1,1818),(3,1824),(2,1825),(2,1828),(2,1829),(1,1840),(2,1856),(4,1857),(2,1858),(2,1860),(4,1861),(2,1862),(6,1872),(8,1873),(2,1874),(4,1876),(6,1877),(2,1878),(6,1888),(4,1889),(2,1892),(2,1893),(2,1904),(1,1920),(2,1921),(1,1922),(3,1936),(4,1937),(1,1938),(3,1952),(2,1953),(1,1968)]) (by decide +kernel) (by decide +kernel) face44_pos (by decide +kernel)

private theorem row73_pos : PositiveOnBudget (axes 73) (terms 73) :=
  positive_product_of_lift (FourSectionData.axes 17) (axes 73) 16 ![0,2,1,4]
    (by decide +kernel) (by decide +kernel) (terms 73) face17
    [factorTable [(1,0),(1,1)],
    factorTable [(1,0),(1,1)],
    factorTable [(1,0),(1,4),(1,64)],
    factorTable [(1,0),(1,16),(1,256)],
    factorTable [(1,0),(1,16),(1,256)],
    factorTable [(1,0),(1,64)]] (factorTable []) (by decide +kernel) (by decide +kernel) face17_pos (by decide +kernel)

private theorem row77_pos : PositiveOnBudget (axes 77) (terms 77) :=
  positive_product_of_lift (FiveSectionData.axes 44) (axes 77) 0 ![0,1,2,3,4]
    (by decide +kernel) (by decide +kernel) (terms 77) face44
    [factorTable [(1,0),(1,1)],
    factorTable [(1,0),(1,1)],
    factorTable [(1,0),(1,4),(1,16),(1,20),(1,64),(1,80),(1,256),(1,320)]] (factorTable []) (by decide +kernel) (by decide +kernel) face44_pos (by decide +kernel)

private theorem bounds51 : boundsCheck 51 = true := by decide +kernel

private theorem comparison51 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 51) (terms 51) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity51 : GaleNumeratorBudget.SectionIdentity (axes 51)
    (fun x => SectionPolynomial.value x (terms 51)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 51 bounds51 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison51

private theorem budget51 : BudgetOn (Finset.univ.map (axes 51)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 51) (Finset.Subset.refl _) (terms 51) identity51 row51_pos

private theorem code51 : code (Finset.univ.map (axes 51)) = 5028 := by decide +kernel

private theorem bounds55 : boundsCheck 55 = true := by decide +kernel

private theorem comparison55 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 55) (terms 55) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity55 : GaleNumeratorBudget.SectionIdentity (axes 55)
    (fun x => SectionPolynomial.value x (terms 55)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 55 bounds55 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison55

private theorem budget55 : BudgetOn (Finset.univ.map (axes 55)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 55) (Finset.Subset.refl _) (terms 55) identity55 row55_pos

private theorem code55 : code (Finset.univ.map (axes 55)) = 5012 := by decide +kernel

private theorem bounds73 : boundsCheck 73 = true := by decide +kernel

private theorem comparison73 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 73) (terms 73) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity73 : GaleNumeratorBudget.SectionIdentity (axes 73)
    (fun x => SectionPolynomial.value x (terms 73)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 73 bounds73 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison73

private theorem budget73 : BudgetOn (Finset.univ.map (axes 73)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 73) (Finset.Subset.refl _) (terms 73) identity73 row73_pos

private theorem code73 : code (Finset.univ.map (axes 73)) = 4773 := by decide +kernel

private theorem bounds77 : boundsCheck 77 = true := by decide +kernel

private theorem comparison77 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 77) (terms 77) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity77 : GaleNumeratorBudget.SectionIdentity (axes 77)
    (fun x => SectionPolynomial.value x (terms 77)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 77 bounds77 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison77

private theorem budget77 : BudgetOn (Finset.univ.map (axes 77)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 77) (Finset.Subset.refl _) (terms 77) identity77 row77_pos

private theorem code77 : code (Finset.univ.map (axes 77)) = 4747 := by decide +kernel

theorem certified : Raw [5028,5012,4773,4747] := by
  intro V A M μ x hA hμ hx hg hn hcode
  rcases List.mem_cons.mp hcode with h | h
  · exact use_budget budget51 V A M μ x hA hμ hx hg hn (h.trans code51.symm)
  · rcases List.mem_cons.mp h with h | h
    · exact use_budget budget55 V A M μ x hA hμ hx hg hn (h.trans code55.symm)
    · rcases List.mem_cons.mp h with h | h
      · exact use_budget budget73 V A M μ x hA hμ hx hg hn (h.trans code73.symm)
      · exact use_budget budget77 V A M μ x hA hμ hx hg hn ((List.mem_singleton.mp h).trans code77.symm)

end OMA.MDO4.PrincipalMiddleProducts

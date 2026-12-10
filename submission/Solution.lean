import Mathlib

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PhysicsCommons.PC006508

abbrev Plane := ℝ × ℝ
abbrev Lattice := ℤ × ℤ

/-- A lattice shift together with the displacement of each labeled lattice site. -/
abbrev MatchingSample := Plane × (Lattice → Plane)

def unitCell : Set Plane := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1

def latticePoint (z : Lattice) : Plane := (z.1, z.2)

def position (sample : MatchingSample) (z : Lattice) : Plane :=
  latticePoint z + sample.1 + sample.2 z

def integerPart (x : Plane) : Lattice := (⌊x.1⌋, ⌊x.2⌋)

/-- Translate both endpoints and relabel to put the shifted origin back in the unit cell. -/
def translateMatching (t : Plane) (sample : MatchingSample) : MatchingSample :=
  let shifted := sample.1 + t
  let offset := integerPart shifted
  (shifted - latticePoint offset, fun z => sample.2 (z - offset))

theorem measurable_translateMatching (t : Plane) : Measurable (translateMatching t) := by
  have shifted : Measurable (fun sample : MatchingSample => sample.1 + t) :=
    measurable_fst.add measurable_const
  have integerPart_measurable : Measurable integerPart :=
    (Int.measurable_floor.comp measurable_fst).prodMk
      (Int.measurable_floor.comp measurable_snd)
  have offset := integerPart_measurable.comp shifted
  refine (shifted.sub ((measurable_of_countable latticePoint).comp offset)).prodMk ?_
  refine Measurable.of_eval fun z => ?_
  have evaluation : Measurable (fun p : (Lattice → Plane) × Lattice => p.1 (z - p.2)) :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply (z - n)
  exact evaluation.comp (measurable_snd.prodMk offset)

def pointMeasure (sample : MatchingSample) : Measure Plane :=
  Measure.sum fun z : Lattice => Measure.dirac (position sample z)

theorem measurable_position (z : Lattice) :
    Measurable (fun sample : MatchingSample => position sample z) := by
  exact (measurable_const.add measurable_fst).add ((measurable_pi_apply z).comp measurable_snd)

theorem measurable_pointMeasure : Measurable pointMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [pointMeasure, Measure.sum_apply _ hB]
  exact Measurable.tsum fun z =>
    (Measure.measurable_coe hB).comp (Measure.measurable_dirac.comp (measurable_position z))

theorem position_translateMatching (t : Plane) (sample : MatchingSample) (z : Lattice) :
    position (translateMatching t sample) z =
      position sample (z - integerPart (sample.1 + t)) + t := by
  apply Prod.ext <;>
    simp only [position, translateMatching, latticePoint, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, Int.cast_sub] <;>
    ring

theorem pointMeasure_translateMatching (t : Plane) (sample : MatchingSample) :
    pointMeasure (translateMatching t sample) =
      Measure.map (fun x : Plane => x + t) (pointMeasure sample) := by
  have ht : Measurable (fun x : Plane => x + t) := measurable_id.add measurable_const
  simp only [pointMeasure, Measure.map_sum ht.aemeasurable, Measure.map_dirac' ht,
    position_translateMatching]
  ext B hB
  simp only [Measure.sum_apply _ hB, sub_eq_add_neg]
  exact (Equiv.addRight (-integerPart (sample.1 + t))).tsum_eq
    (fun z => Measure.dirac (position sample z + t) B)

/-- Squared Euclidean length of the displacement from the site in the unit cell. -/
def squaredDisplacement (sample : MatchingSample) : ℝ≥0∞ :=
  let d := sample.2 0
  ENNReal.ofReal (d.1 ^ 2 + d.2 ^ 2)

structure IsStationaryL2Matching (μ : Measure MatchingSample) : Prop where
  probability : IsProbabilityMeasure μ
  uniform_shift : Measure.map Prod.fst μ = (volume : Measure Plane).restrict unitCell
  stationary : ∀ t : Plane, MeasurePreserving (translateMatching t) μ μ
  simple_locally_finite : ∀ᵐ sample ∂μ,
    Function.Injective (position sample) ∧ IsLocallyFiniteMeasure (pointMeasure sample)
  unit_intensity : ∀ B : Set Plane, MeasurableSet B →
    (∫⁻ sample, pointMeasure sample B ∂μ) = volume B
  finite_second_moment : (∫⁻ sample, squaredDisplacement sample ∂μ) < ∞

/-- The count in each bounded Borel set is recoverable from its exterior counting measure. -/
def NumberRigid (μ : Measure MatchingSample) : Prop :=
  ∀ B : Set Plane, MeasurableSet B → Bornology.IsBounded B →
    ∃ f : Measure Plane → ℕ, Measurable f ∧
      ∀ᵐ sample ∂μ, pointMeasure sample B = (f ((pointMeasure sample).restrict Bᶜ) : ℝ≥0∞)

end PhysicsCommons.PC006508

namespace PhysicsCommons.PC006508

open Filter

/-- Coupling criterion for failure of measurable reconstruction from the exterior.
The coupling need only have nonzero mass and both marginals absolutely continuous. -/
theorem not_numberRigid_of_coupling {μ : Measure MatchingSample}
    (ν : Measure (MatchingSample × MatchingSample)) (hν : ν ≠ 0)
    (h₁ : ν.map Prod.fst ≪ μ) (h₂ : ν.map Prod.snd ≪ μ)
    (B : Set Plane) (hB : MeasurableSet B) (hBd : Bornology.IsBounded B)
    (hchange : ∀ᵐ p ∂ν,
      (pointMeasure p.1).restrict Bᶜ = (pointMeasure p.2).restrict Bᶜ ∧
      pointMeasure p.1 B ≠ pointMeasure p.2 B) :
    ¬ NumberRigid μ := by
  intro hrigid
  obtain ⟨f, _, hf⟩ := hrigid B hB hBd
  have he₁ := ae_of_ae_map measurable_fst.aemeasurable (h₁.ae_le hf)
  have he₂ := ae_of_ae_map measurable_snd.aemeasurable (h₂.ae_le hf)
  have hfalse : ∀ᵐ _ : MatchingSample × MatchingSample ∂ν, False := by
    filter_upwards [he₁, he₂, hchange] with p hp₁ hp₂ hp
    exact hp.2 (hp₁.trans (by rw [hp.1, ← hp₂]))
  exact (ae_neBot.mpr hν).ne (eventually_false_iff_eq_bot.mp hfalse)

/-- If a pair differs by the deletion of one point in a set of finite count,
then its exterior measures coincide and its interior counts differ. -/
theorem changed_interior_of_deleted_point (a b : MatchingSample) {B : Set Plane}
    (hB : MeasurableSet B) (x : Plane) (hx : x ∈ B)
    (hfin : pointMeasure b B < ∞)
    (hdelete : pointMeasure a = pointMeasure b + Measure.dirac x) :
    (pointMeasure a).restrict Bᶜ = (pointMeasure b).restrict Bᶜ ∧
      pointMeasure a B ≠ pointMeasure b B := by
  constructor
  · ext A hA
    simp [hdelete, Measure.restrict_apply hA, Measure.dirac_apply' _ (hA.inter hB.compl), hx]
  · rw [hdelete, Measure.add_apply, Measure.dirac_apply_of_mem hx]
    exact (ENNReal.lt_add_right hfin.ne (by norm_num)).ne'

/-- A positive-mass event on which a law-preserving change deletes one interior point
rules out reconstruction for the matching law. -/
theorem not_numberRigid_of_transform {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (sample : Ω → MatchingSample) (hs : Measurable sample)
    (transform : Ω → Ω) (ht : MeasurePreserving transform P P)
    (good : Set Ω) (hgood : 0 < P good)
    (B : Set Plane) (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (heffect : ∀ s ∈ good, ∃ x ∈ B,
      pointMeasure (sample (transform s)) B < ∞ ∧
      pointMeasure (sample s) = pointMeasure (sample (transform s)) + Measure.dirac x) :
    ¬ NumberRigid (P.map sample) := by
  intro hrigid
  obtain ⟨f, _, hf⟩ := hrigid B hB hb
  have he := ae_of_ae_map hs.aemeasurable hf
  have htrans := ae_of_ae_map ht.measurable.aemeasurable (ht.map_eq.symm ▸ he)
  have hnull : ∀ᵐ s ∂P, s ∉ good := by
    filter_upwards [he, htrans] with s h₁ h₂
    intro hs_good
    obtain ⟨x, hx, hfinite, hdelete⟩ := heffect s hs_good
    obtain ⟨hEq, hNe⟩ := changed_interior_of_deleted_point _ _ hB x hx hfinite hdelete
    exact hNe (h₁.trans (by rw [hEq, ← h₂]))
  exact hgood.ne' (measure_eq_zero_iff_ae_notMem.mpr hnull)

namespace Geometry

def side (k : ℕ) : ℕ := 4 ^ (k + 5)

def capacity (k : ℕ) : ℕ := (k + 2) * (k + 3)

def spacing (k : ℕ) : ℕ := 2 ^ (k + 1)

theorem capacity_pos (k : ℕ) : 0 < capacity k := by
  unfold capacity
  positivity

theorem side_pos (k : ℕ) : 0 < side k := by
  unfold side
  positivity

theorem side_succ (k : ℕ) : side (k+1) = 4 * side k := by
  unfold side
  rw [show k + 1 + 5 = k + 5 + 1 by omega, pow_succ, mul_comm]

theorem capacity_le_power (k : ℕ) : capacity k ≤ 2^(k+3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : capacity (k+1) ≤ 2 * capacity k := by
      unfold capacity
      nlinarith [Nat.zero_le (k*k)]
    refine hstep.trans ?_
    rw [show k + 1 + 3 = k + 3 + 1 by omega, pow_succ]
    simpa only [mul_comm] using Nat.mul_le_mul_left 2 ih

theorem side_multiple (k : ℕ) : side k = 2 ^ (2*k+10) := by
  unfold side
  rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul]
  exact congrArg (fun n : ℕ => (2 : ℕ)^n) (by omega)

theorem lane_extent (k : ℕ) : 16 * capacity k * spacing k ≤ side k / 2 := by
  have hh := Nat.mul_le_mul_right (spacing k) (Nat.mul_le_mul_left 16 (capacity_le_power k))
  have hpow : 16 * 2 ^ (k+3) * spacing k = 2 ^ (2*k+8) := by
    unfold spacing
    rw [show (16 : ℕ) = 2^4 by decide, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [hpow] at hh
  refine hh.trans ?_
  rw [side_multiple, show 2*k+10 = 2*k+8+2 by omega,
    pow_add (2 : ℕ) (2*k+8) 2]
  change 2^(2*k+8) ≤ 2^(2*k+8) * 4 / 2
  omega

/-- The child and lane within a parent square. -/
structure Lane (k : ℕ) where
  col : Fin 4
  row : Fin 4
  index : Fin (capacity k)
  deriving DecidableEq

variable {k : ℕ}

def Lane.childIndex (a : Lane k) : ℕ := 4 * a.row.val + a.col.val

def Lane.hIndex (a : Lane k) : ℕ := a.col.val * capacity k + a.index.val

def Lane.vIndex (a : Lane k) : ℕ := a.childIndex * capacity k + a.index.val

theorem Lane.childIndex_lt (a : Lane k) : a.childIndex < 16 := by
  unfold childIndex
  have := a.col.isLt
  have := a.row.isLt
  omega

private theorem index_lt_mul {base digit size bound : ℕ}
    (hb : base < bound) (hd : digit < size) : base * size + digit < bound * size := by
  calc
    _ < (base+1) * size := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hb

theorem Lane.hIndex_lt (a : Lane k) : a.hIndex < 4 * capacity k :=
  index_lt_mul a.col.isLt a.index.isLt

theorem Lane.vIndex_lt (a : Lane k) : a.vIndex < 16 * capacity k :=
  index_lt_mul a.childIndex_lt a.index.isLt

private theorem index_unique {base digit base' digit' size : ℕ}
    (hd : digit < size) (hd' : digit' < size)
    (h : base * size + digit = base' * size + digit') :
    base = base' ∧ digit = digit' := by
  have hb : base = base' := by
    rcases lt_trichotomy base base' with hl | he | hg
    · have := index_lt_mul hl hd
      omega
    · exact he
    · have := index_lt_mul hg hd'
      omega
  refine ⟨hb, ?_⟩
  subst base'
  omega

theorem Lane.vIndex_injective : Function.Injective (Lane.vIndex (k := k)) := by
  intro a b h
  obtain ⟨hc, hi⟩ := index_unique a.index.isLt b.index.isLt h
  unfold Lane.childIndex at hc
  have har := a.row.isLt
  have hbr := b.row.isLt
  have hac := a.col.isLt
  have hbc := b.col.isLt
  have hr : a.row = b.row := Fin.ext (by omega)
  have hcol : a.col = b.col := Fin.ext (by omega)
  have hidx : a.index = b.index := Fin.ext hi
  cases a
  cases b
  simp_all

def laneOffset (k index : ℕ) : ℕ := 2^k + index * spacing k

theorem laneOffset_lt {i : ℕ} (hi : i < 16 * capacity k) :
    laneOffset k i < side k / 2 := by
  have hp : 2^k < spacing k := by
    unfold spacing
    rw [pow_succ]
    have : 0 < (2 : ℕ)^k := by positivity
    omega
  simpa only [laneOffset, add_comm] using
    (index_lt_mul hi hp).trans_le (lane_extent k)

theorem laneOffset_mod (k i : ℕ) : laneOffset k i % spacing k = 2^k := by
  have hp : 2^k < spacing k := by
    unfold spacing
    rw [pow_succ]
    have : 0 < (2 : ℕ)^k := by positivity
    omega
  unfold laneOffset
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hp]

def Lane.horizontal (a : Lane k) : ℕ :=
  a.row.val * side k + (side k / 2 + laneOffset k a.hIndex)

def Lane.vertical (a : Lane k) : ℕ :=
  side (k+1) / 2 + laneOffset k a.vIndex

private theorem h_slot_lt (a : Lane k) : laneOffset k a.hIndex < side k / 2 := by
  apply laneOffset_lt
  exact a.hIndex_lt.trans_le (Nat.mul_le_mul_right _ (by decide))

theorem Lane.horizontal_in_child (a : Lane k) :
    a.row.val * side k ≤ a.horizontal ∧ a.horizontal < (a.row.val+1) * side k := by
  unfold horizontal
  rw [Nat.add_mul, one_mul]
  have h := h_slot_lt a
  omega

theorem Lane.horizontal_injective : Function.Injective (Lane.horizontal (k := k)) := by
  intro a b h
  have ha : side k / 2 + laneOffset k a.hIndex < side k := by
    have := h_slot_lt a
    omega
  have hb : side k / 2 + laneOffset k b.hIndex < side k := by
    have := h_slot_lt b
    omega
  obtain ⟨hr, ho⟩ := index_unique ha hb h
  have hmul : a.hIndex * spacing k = b.hIndex * spacing k := by
    unfold laneOffset at ho
    omega
  have hspace : 0 < spacing k := by unfold spacing; positivity
  have hind := Nat.eq_of_mul_eq_mul_right hspace hmul
  obtain ⟨hc, hi⟩ := index_unique a.index.isLt b.index.isLt hind
  have hr' : a.row = b.row := Fin.ext hr
  have hc' : a.col = b.col := Fin.ext hc
  have hi' : a.index = b.index := Fin.ext hi
  cases a
  cases b
  simp_all

theorem Lane.vertical_injective : Function.Injective (Lane.vertical (k := k)) := by
  intro a b h
  unfold vertical laneOffset at h
  have hmul : a.vIndex * spacing k = b.vIndex * spacing k := by omega
  have hspace : 0 < spacing k := by unfold spacing; positivity
  exact Lane.vIndex_injective (Nat.eq_of_mul_eq_mul_right hspace hmul)

theorem Lane.vertical_in_parent (a : Lane k) : a.vertical < side (k+1) := by
  have h := laneOffset_lt a.vIndex_lt
  have hs := side_succ k
  unfold vertical
  omega

def horizontalSite (a b : ℤ) : Lattice := (2*a, 2*b)

def verticalSite (a b : ℤ) : Lattice := (2*a+1, 2*b+1)

def reservoirSite (a b : ℤ) : Lattice := (2*a, 2*b+1)

theorem horizontal_ne_vertical (a b a' b' : ℤ) :
    horizontalSite a b ≠ verticalSite a' b' := by
  intro h
  have hc := congrArg Prod.fst h
  change 2*a = 2*a'+1 at hc
  omega

theorem horizontal_ne_reservoir (a b a' b' : ℤ) :
    horizontalSite a b ≠ reservoirSite a' b' := by
  intro h
  have hc := congrArg Prod.snd h
  change 2*b = 2*b'+1 at hc
  omega

theorem vertical_ne_reservoir (a b a' b' : ℤ) :
    verticalSite a b ≠ reservoirSite a' b' := by
  intro h
  have hc := congrArg Prod.fst h
  change 2*a+1 = 2*a' at hc
  omega

end Geometry

namespace FiniteProduct

variable {ι : Type} {A : ι → Type}
variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
variable [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

def uniform (i : ι) : Measure (A i) := Measure.uniformOfFinset Finset.univ

instance (i : ι) : IsProbabilityMeasure (uniform (A := A) i) := by
  classical
  refine ⟨?_⟩
  rw [uniform, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
  have hcard : Fintype.card (A i) ≠ 0 := Fintype.card_ne_zero
  exact ENNReal.div_self (by exact_mod_cast hcard) (ENNReal.natCast_ne_top _)

theorem uniform_perm (i : ι) (e : Equiv.Perm (A i)) :
    (uniform (A := A) i).map e = uniform i := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton a)]
  have h : e ⁻¹' {a} = {e.symm a} := by
    ext b
    simp [Equiv.eq_symm_apply]
  rw [h]
  simp [uniform]

def law : Measure ((i : ι) → A i) := Measure.infinitePi uniform

/-- A coordinatewise permutation preserves independent uniform draws.
This applies to cyclic increments along an ancestor chain selected by the geometry. -/
theorem law_perm (e : ∀ i, Equiv.Perm (A i)) :
    MeasurePreserving (fun (a : ∀ i, A i) i => e i (a i)) law law := by
  have he (i : ι) : Measurable (e i) := measurable_of_countable _
  refine ⟨Measurable.of_eval fun i => (he i).comp (measurable_pi_apply i), ?_⟩
  rw [law, Measure.infinitePi_map_pi _ he]
  simp_rw [uniform_perm]

theorem law_eval_singleton (i : ι) (v : A i) :
    law (A := A) {x | x i = v} = (Fintype.card (A i) : ℝ≥0∞)⁻¹ := by
  have h := Measure.infinitePi_map_eval (uniform (A := A)) i
  have hf : Measurable (fun x : ∀ j, A j => x i) := measurable_pi_apply i
  calc
    _ = ((law (A := A)).map (fun x => x i)) {v} :=
      (Measure.map_apply hf (measurableSet_singleton v)).symm
    _ = _ := by rw [law, h]; simp [uniform]

/-- A probability law on a finite set with equal atom masses is uniform. -/
theorem mass_eq_inv_card {α : Type} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    (same : ∀ x y : α, μ {x} = μ {y}) (a : α) :
    μ {a} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  have huniv : (⋃ x : α, ({x} : Set α)) = Set.univ := by ext x; simp
  have hdis : Pairwise (fun x y : α => Disjoint ({x} : Set α) {y}) := by
    intro x y hxy
    simpa using hxy
  have hmul : (Fintype.card α : ℝ≥0∞) * μ {a} = 1 := by
    have h := measure_iUnion hdis (fun x : α => measurableSet_singleton x)
      (μ := μ)
    simpa only [huniv, tsum_fintype, measure_univ, same _ a, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Nat.cast_ofNat] using h.symm
  have h₀ : (Fintype.card α : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  calc
    μ {a} = (Fintype.card α : ℝ≥0∞)⁻¹ * ((Fintype.card α : ℝ≥0∞) * μ {a}) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel h₀ (ENNReal.natCast_ne_top _), one_mul]
    _ = _ := by rw [hmul, mul_one]

end FiniteProduct

namespace CapacityProbability

def telescope (k : ℕ) : ℝ := ((k : ℝ) + 2)⁻¹ - ((k : ℝ) + 3)⁻¹

theorem telescope_eq (k : ℕ) : telescope k = (Geometry.capacity k : ℝ)⁻¹ := by
  unfold telescope Geometry.capacity
  push_cast
  have h₂ : (k : ℝ) + 2 ≠ 0 := by positivity
  have h₃ : (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

theorem telescope_nonneg (k : ℕ) : 0 ≤ telescope k := by
  rw [telescope_eq]
  positivity

theorem telescope_hasSum : HasSum telescope (1/2 : ℝ) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg telescope_nonneg _).2
  have hsum (n : ℕ) :
      ∑ k ∈ Finset.range n, telescope k = (1/2 : ℝ) - ((n : ℝ) + 2)⁻¹ := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, telescope, Nat.cast_succ]
      rw [show (n : ℝ) + 1 + 2 = (n : ℝ) + 3 by ring]
      ring
  simp_rw [hsum]
  have hzero : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  simpa using tendsto_const_nhds.sub hzero

theorem capacity_bad_bound (k : ℕ) :
    ((Geometry.capacity k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (telescope k) := by
  have hpos : (0 : ℝ) < Geometry.capacity k := by
    exact_mod_cast Geometry.capacity_pos k
  rw [telescope_eq, ENNReal.ofReal_inv_of_pos hpos]
  simp only [ENNReal.ofReal_natCast]
  exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ (Geometry.capacity k))

/-- A union bound gives positive mass to the event on which no selected edge wraps. -/
theorem capacity_good {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (bad : ℕ → Set Ω) (hbad : ∀ k, MeasurableSet (bad k))
    (hmass : ∀ k, μ (bad k) ≤ ((Geometry.capacity k + 1 : ℕ) : ℝ≥0∞)⁻¹) :
    0 < μ (⋃ k, bad k)ᶜ := by
  have hu : μ (⋃ k, bad k) ≤ (1/2 : ℝ≥0∞) := by
    calc
      _ ≤ ∑' k, μ (bad k) := measure_iUnion_le bad
      _ ≤ ∑' k, ENNReal.ofReal (telescope k) :=
        ENNReal.tsum_le_tsum fun k => (hmass k).trans (capacity_bad_bound k)
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg telescope_nonneg telescope_hasSum.summable,
          telescope_hasSum.tsum_eq]
        simp only [one_div]
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
  rw [measure_compl (MeasurableSet.iUnion hbad) ((hu.trans_lt (by norm_num)).ne),
    measure_univ]
  exact tsub_pos_of_lt (hu.trans_lt (by norm_num))

end CapacityProbability

namespace AncestorCounts

/-- A hierarchy with sixteen children at each positive level. -/
structure Hierarchy (X : ℕ → Type) where
  parent : ∀ k, X k → X (k+1)
  child : ∀ k, X (k+1) → Fin 16 → X k
  child_injective : ∀ k x, Function.Injective (child k x)
  child_iff : ∀ k x y, (∃ j, child k x j = y) ↔ parent k y = x

variable {X : ℕ → Type}

def ancestors (H : Hierarchy X) (root : X 0) : ∀ k, X k
  | 0 => root
  | k + 1 => H.parent k (ancestors H root k)

open Classical in
def increment (H : Hierarchy X) (root : X 0) (F : ∀ k, X k → ℕ)
    (k : ℕ) (x : X k) : ℕ := F k x + if x = ancestors H root k then 1 else 0

def count (H : Hierarchy X) (F : ∀ k, X k → ℕ) : ∀ k, X k → ℤ
  | 0, x => (Geometry.capacity 0 : ℤ) - F 0 x
  | k+1, x => (Geometry.capacity (k+1) : ℤ) - F (k+1) x +
    ∑ j : Fin 16, (F k (H.child k x j) : ℤ)

private theorem cast_ite_bit (p : Prop) [Decidable p] :
    ((if p then 1 else 0 : ℕ) : ℤ) = (if p then 1 else 0) := by
  split_ifs <;> simp

open Classical in
theorem count_increment_zero (H : Hierarchy X) (root : X 0) (F : ∀ k, X k → ℕ)
    (x : X 0) :
    count H (increment H root F) 0 x = count H F 0 x - (if x = root then 1 else 0) := by
  classical
  by_cases hx : x = root <;> simp [count, increment, ancestors, hx, sub_sub]

theorem count_increment_succ (H : Hierarchy X) (root : X 0) (F : ∀ k, X k → ℕ)
    (k : ℕ) (x : X (k+1)) :
    count H (increment H root F) (k+1) x = count H F (k+1) x := by
  classical
  have hsum : ∑ j : Fin 16, (if H.child k x j = ancestors H root k then (1 : ℤ) else 0) =
      (if x = ancestors H root (k+1) then 1 else 0) := by
    by_cases hx : x = ancestors H root (k+1)
    · obtain ⟨j, hj⟩ := (H.child_iff k x (ancestors H root k)).mpr hx.symm
      rw [if_pos hx, Finset.sum_eq_single j]
      · simp [hj]
      · intro j' _ hne
        have hm : H.child k x j' ≠ ancestors H root k := fun he =>
          hne (H.child_injective k x (he.trans hj.symm))
        simp [hm]
      · simp
    · rw [if_neg hx]
      apply Finset.sum_eq_zero
      intro j _
      have hm : H.child k x j ≠ ancestors H root k := fun he =>
        hx ((H.child_iff k x (ancestors H root k)).mp ⟨j, he⟩).symm
      simp [hm]
  simp only [count, increment, Nat.cast_add, cast_ite_bit, Finset.sum_add_distrib]
  rw [hsum]
  ring

end AncestorCounts

namespace Grid

open Geometry AncestorCounts

/-- The base offset and the digits specifying how successive grids are nested. -/
structure Digits where
  start : Lattice
  step : ℕ → Fin 4 × Fin 4

def offset (D : Digits) : ℕ → Lattice
  | 0 => D.start
  | k+1 => offset D k + ((side k : ℤ) * (D.step k).1.val,
    (side k : ℤ) * (D.step k).2.val)

def parent (D : Digits) (k : ℕ) (x : Lattice) : Lattice :=
  ((x.1 - (D.step k).1.val) / 4, (x.2 - (D.step k).2.val) / 4)

def child (D : Digits) (k : ℕ) (p : Lattice) (j : Fin 16) : Lattice :=
  (4*p.1 + (D.step k).1.val + j.val % 4, 4*p.2 + (D.step k).2.val + j.val / 4)

theorem child_injective (D : Digits) (k : ℕ) (x : Lattice) :
    Function.Injective (child D k x) := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change 4*x.1 + (D.step k).1.val + a.val % 4 = 4*x.1 + (D.step k).1.val + b.val % 4 at h₁
  change 4*x.2 + (D.step k).2.val + a.val / 4 = 4*x.2 + (D.step k).2.val + b.val / 4 at h₂
  have h₁' : a.val % 4 = b.val % 4 := by exact_mod_cast add_left_cancel h₁
  have h₂' : a.val / 4 = b.val / 4 := by exact_mod_cast add_left_cancel h₂
  exact Fin.ext (by omega)

theorem parent_child (D : Digits) (k : ℕ) (p : Lattice) (j : Fin 16) :
    parent D k (child D k p j) = p := by
  have hj := j.isLt
  apply Prod.ext <;> simp only [parent, child] <;> omega

theorem exists_child (D : Digits) (k : ℕ) (x : Lattice) :
    ∃ j, child D k (parent D k x) j = x := by
  let i := ((x.1 - (D.step k).1.val) % 4).toNat
  let j := ((x.2 - (D.step k).2.val) % 4).toNat
  have hi : i < 4 := by dsimp [i]; omega
  have hj : j < 4 := by dsimp [j]; omega
  refine ⟨⟨4*j+i, by omega⟩, ?_⟩
  have he₁ : (4*j+i) % 4 = i := by omega
  have he₂ : (4*j+i) / 4 = j := by omega
  apply Prod.ext <;> simp only [parent, child, he₁, he₂] <;> dsimp [i, j] <;> omega

def hierarchy (D : Digits) : Hierarchy (fun _ => Lattice) where
  parent := parent D
  child := child D
  child_injective := child_injective D
  child_iff k x y := by
    constructor
    · rintro ⟨j, rfl⟩
      exact parent_child D k x j
    · intro h
      obtain ⟨j, hj⟩ := exists_child D k y
      exact ⟨j, h ▸ hj⟩

/-- Integer coordinates of a square's lower corner. -/
def corner (D : Digits) (k : ℕ) (x : Lattice) : Lattice :=
  offset D k + ((side k : ℤ) * x.1, (side k : ℤ) * x.2)

theorem corner_child (D : Digits) (k : ℕ) (p : Lattice) (j : Fin 16) :
    corner D k (child D k p j) =
      corner D (k+1) p + ((side k : ℤ) * (j.val % 4), (side k : ℤ) * (j.val / 4)) := by
  rw [corner, corner, offset, side_succ]
  apply Prod.ext <;> simp only [child, Prod.fst_add, Prod.snd_add, Nat.cast_mul, Nat.cast_ofNat]
  all_goals ring

end Grid

namespace RandomOffsets

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev TwoAdic := PadicInt 2

local instance : MeasurableSpace TwoAdic := borel TwoAdic
local instance : BorelSpace TwoAdic := ⟨rfl⟩

def haar : Measure TwoAdic := Measure.addHaarMeasure ⊤

instance : IsProbabilityMeasure haar := by
  refine ⟨?_⟩
  rw [haar]
  exact Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts TwoAdic))

theorem haar_add (z : ℤ) :
    MeasurePreserving (fun x : TwoAdic => (z : TwoAdic) + x) haar haar := by
  unfold haar
  exact measurePreserving_add_left _ _

def residue (n : ℕ) (x : TwoAdic) : ℕ := (PadicInt.toZModPow n x).val

theorem residue_lt (n : ℕ) (x : TwoAdic) : residue n x < 2^n := by
  unfold residue
  exact ZMod.val_lt _

theorem residue_mod (m n : ℕ) (hmn : m ≤ n) (x : TwoAdic) :
    residue n x % 2^m = residue m x := by
  have h := PadicInt.cast_toZModPow m n hmn x
  rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow n x),
    ZMod.cast_natCast (pow_dvd_pow 2 hmn)] at h
  simpa only [ZMod.val_natCast, residue] using congrArg ZMod.val h

theorem residue_add (n : ℕ) (z : ℤ) (x : TwoAdic) :
    (residue n ((z : TwoAdic) + x) : ℤ) = (z + residue n x) % (2^n : ℕ) := by
  have hcast : ((residue n x : ℤ) : ZMod (2^n)) = PadicInt.toZModPow n x := by
    rw [Int.cast_natCast, residue, ZMod.natCast_zmod_val]
  change ((PadicInt.toZModPow n ((z : TwoAdic) + x)).val : ℤ) = _
  rw [map_add, map_intCast, ← hcast, ← Int.cast_add, ZMod.val_intCast]

theorem measurable_residue (n : ℕ) : Measurable (residue n) := by
  apply measurable_to_countable
  intro i
  apply IsOpen.measurableSet
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨(2 : ℝ) ^ (-(n : ℤ)), by positivity, ?_⟩
  intro y hy
  have hdist : dist y x < (2 : ℝ) ^ (-(n : ℤ)) := hy
  have hk := (PadicInt.norm_le_pow_iff_mem_span_pow (y-x) n).mp hdist.le
  have hz : PadicInt.toZModPow n y = PadicInt.toZModPow n x := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hk
    exact hk
  change residue n y = residue n i
  exact (congrArg ZMod.val hz).trans hx

local instance (n : ℕ) : MeasurableSpace (ZMod (2^n)) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (ZMod (2^n)) := ⟨fun _ => trivial⟩

theorem measurable_mod (n : ℕ) :
    Measurable (fun x : TwoAdic => PadicInt.toZModPow n x) := by
  refine measurable_to_countable fun x => ?_
  convert (measurable_residue n) (measurableSet_singleton (residue n x)) using 1
  ext y
  change (PadicInt.toZModPow n y = PadicInt.toZModPow n x) ↔
    (PadicInt.toZModPow n y).val = (PadicInt.toZModPow n x).val
  exact (ZMod.val_injective (2^n)).eq_iff.symm

theorem haar_mod_singleton (n : ℕ) (a : ZMod (2^n)) :
    haar ((fun x : TwoAdic => PadicInt.toZModPow n x) ⁻¹' {a}) = ((2^n : ℕ) : ℝ≥0∞)⁻¹ := by
  let R (x : TwoAdic) := PadicInt.toZModPow n x
  let μ := haar.map R
  have hm : Measurable R := measurable_mod n
  have : IsProbabilityMeasure μ := by
    constructor
    change (haar.map R) Set.univ = 1
    simp [Measure.map_apply hm MeasurableSet.univ]
  have hmap (b : ZMod (2^n)) : μ {b} = haar (R ⁻¹' {b}) :=
    Measure.map_apply hm (measurableSet_singleton b)
  rw [← hmap]
  have hequal (a b : ZMod (2^n)) : μ {a} = μ {b} := by
    let z : ℤ := (b-a).val
    let T (x : TwoAdic) := (z : TwoAdic) + x
    have ht : MeasurePreserving T haar haar := haar_add z
    have hz : (z : ZMod (2^n)) = b-a := by
      dsimp [z]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hpre : T ⁻¹' (R ⁻¹' {b}) = R ⁻¹' {a} := by
      ext x
      change PadicInt.toZModPow n ((z : TwoAdic) + x) = b ↔ R x = a
      rw [map_add, map_intCast, hz]
      change b-a+R x = b ↔ R x = a
      exact ⟨fun h => add_left_cancel (h.trans (sub_add_cancel b a).symm),
        fun h => h ▸ sub_add_cancel b a⟩
    rw [hmap, hmap, ← hpre, ← Measure.map_apply ht.measurable
      (hm (measurableSet_singleton b)), ht.map_eq]
  simpa [ZMod.card] using FiniteProduct.mass_eq_inv_card μ hequal a

def squareResidue (x : TwoAdic) (k : ℕ) : ℕ := residue (2*k+10) x

theorem squareResidue_lt (x : TwoAdic) (k : ℕ) : squareResidue x k < Geometry.side k :=
  by rw [Geometry.side_multiple]; exact residue_lt (2*k+10) x

theorem squareResidue_mod (x : TwoAdic) (k : ℕ) :
    squareResidue x (k+1) % Geometry.side k = squareResidue x k := by
  rw [Geometry.side_multiple]
  exact residue_mod _ _ (by omega) x

def digit (x : TwoAdic) (k : ℕ) : Fin 4 :=
  ⟨squareResidue x (k+1) / Geometry.side k, by
    have h := squareResidue_lt x (k+1)
    rw [Geometry.side_succ] at h
    exact (Nat.div_lt_iff_lt_mul (Geometry.side_pos k)).mpr h⟩

theorem squareResidue_succ (x : TwoAdic) (k : ℕ) :
    squareResidue x (k+1) =
      squareResidue x k + Geometry.side k * (digit x k).val := by
  simpa only [digit, squareResidue_mod] using
    (Nat.mod_add_div (squareResidue x (k+1)) (Geometry.side k)).symm

def digits (w : TwoAdic × TwoAdic) : Grid.Digits where
  start := (squareResidue w.1 0, squareResidue w.2 0)
  step k := (digit w.1 k, digit w.2 k)

theorem offset_digits (w : TwoAdic × TwoAdic) (k : ℕ) :
    Grid.offset (digits w) k = ((squareResidue w.1 k : ℤ), (squareResidue w.2 k : ℤ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Grid.offset, ih]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, digits] <;>
      exact_mod_cast (squareResidue_succ _ k).symm

theorem measurable_offset (k : ℕ) :
    Measurable fun w : TwoAdic × TwoAdic => Grid.offset (digits w) k := by
  simp_rw [offset_digits]
  have hm : Measurable (fun a : ℕ => (a : ℤ)) := measurable_of_countable _
  exact (hm.comp ((measurable_residue _).comp measurable_fst)).prodMk
    (hm.comp ((measurable_residue _).comp measurable_snd))

end RandomOffsets

namespace Slots

def cellAt (z : Lattice) : Set Plane :=
  Set.Ico (z.1 : ℝ) (z.1 + 1) ×ˢ Set.Ico (z.2 : ℝ) (z.2 + 1)

theorem floor_of_mem {z : Lattice} {x : Plane} (h : x ∈ cellAt z) :
    integerPart x = z := by
  apply Prod.ext
  · exact Int.floor_eq_iff.mpr h.1
  · exact Int.floor_eq_iff.mpr h.2

theorem cells_disjoint {z w : Lattice} (h : z ≠ w) : Disjoint (cellAt z) (cellAt w) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact h ((floor_of_mem hx).symm.trans (floor_of_mem hy))

/-- The fractional offsets within a reservoir's anchor cell are fixed by the slot index. -/
def slot (z : Lattice) (maximum : ℕ) (i : Fin maximum) : Plane :=
  ((z.1 : ℝ) + ((i.val : ℝ) + 1) / ((maximum : ℝ)+1), (z.2 : ℝ) + 1/4)

theorem slot_mem (z : Lattice) (maximum : ℕ) (i : Fin maximum) :
    slot z maximum i ∈ cellAt z := by
  have hi : (i.val : ℝ) < maximum := by exact_mod_cast i.isLt
  have hd : (0 : ℝ) < (maximum : ℝ) + 1 := by positivity
  have hp : 0 < ((i.val : ℝ) + 1) / ((maximum : ℝ)+1) := by positivity
  have hq : ((i.val : ℝ) + 1) / ((maximum : ℝ)+1) < 1 := by
    apply (div_lt_iff₀ hd).2
    linarith
  change ((z.1 : ℝ) ≤ (z.1 : ℝ) + _ ∧ (z.1 : ℝ) + _ < (z.1 : ℝ) + 1) ∧
    ((z.2 : ℝ) ≤ (z.2 : ℝ) + 1/4 ∧ (z.2 : ℝ) + 1/4 < (z.2 : ℝ) + 1)
  exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩

theorem slot_injective (z : Lattice) (maximum : ℕ) :
    Function.Injective (slot z maximum) := by
  intro i j h
  have he : ((i.val : ℝ) + 1) / ((maximum : ℝ)+1) =
      ((j.val : ℝ) + 1) / ((maximum : ℝ)+1) := add_left_cancel (congrArg Prod.fst h)
  have hd : (maximum : ℝ) + 1 ≠ 0 := by positivity
  have hi := (div_left_inj' hd).mp he
  exact Fin.ext (by exact_mod_cast (add_right_cancel hi))

end Slots

namespace Routes

open PhysicsCommons.PC006508.Geometry Grid

def center (D : Digits) (k : ℕ) (x : Lattice) : Lattice :=
  corner D k x + (((side k / 2 : ℕ) : ℤ), ((side k / 2 : ℕ) : ℤ))

def reservoirCoord (D : Digits) (k : ℕ) (x : Lattice) (i : Fin (capacity k)) : Lattice :=
  reservoirSite ((center D k x).1 + i.val) (center D k x).2

def sourceBlock (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) : Lattice :=
  child D k p ⟨a.childIndex, a.childIndex_lt⟩

def laneRow (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) : ℤ :=
  (corner D (k+1) p).2 + a.horizontal

def laneCol (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) : ℤ :=
  (corner D (k+1) p).1 + a.vertical

def walk (a b : ℤ) (t : ℕ) : ℤ :=
  if a ≤ b then a + t else a - t

theorem walk_injective (a b : ℤ) : Function.Injective (walk a b) := by
  intro i j h
  unfold walk at h
  split_ifs at h <;> omega

theorem walk_mem {a b : ℤ} {t : ℕ} (ht : t < (b-a).natAbs + 1) :
    walk a b t ∈ Set.Icc (min a b) (max a b) := by
  unfold walk
  rcases le_or_gt a b with hab | hab
  · rw [ite_eq_left hab, min_eq_left hab, max_eq_right hab]
    have hn : (0 : ℤ) ≤ b-a := by omega
    rw [← Int.natAbs_of_nonneg hn] at *
    change a ≤ a + t ∧ a + t ≤ b
    omega
  · rw [ite_eq_right (not_le.mpr hab), min_eq_right hab.le, max_eq_left hab.le]
    rw [← Int.natAbs_neg, neg_sub] at ht
    change b ≤ a - t ∧ a - t ≤ a
    omega

def horizontalWalk (start stop row : ℤ) : List Lattice :=
  List.ofFn fun i : Fin ((stop-start).natAbs+1) => horizontalSite (walk start stop i) row

def verticalWalk (start stop col : ℤ) : List Lattice :=
  List.ofFn fun i : Fin ((stop-start).natAbs+1) => verticalSite col (walk start stop i)

def route (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) : List Lattice :=
  horizontalWalk (center D k (sourceBlock D p a)).1 (laneCol D p a) (laneRow D p a) ++
    verticalWalk (laneRow D p a) (center D (k+1) p).2 (laneCol D p a)

theorem route_nodup (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) :
    (route D p a).Nodup := by
  rw [route, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · apply List.nodup_ofFn_ofInjective
    intro i j h
    have he := congrArg Prod.fst h
    apply Fin.ext
    apply walk_injective (center D k (sourceBlock D p a)).1 (laneCol D p a)
    change 2 * walk _ _ i.val = 2 * walk _ _ j.val at he
    omega
  · apply List.nodup_ofFn_ofInjective
    intro i j h
    have he := congrArg Prod.snd h
    apply Fin.ext
    apply walk_injective (laneRow D p a) (center D (k+1) p).2
    change 2 * walk _ _ i.val + 1 = 2 * walk _ _ j.val + 1 at he
    omega
  · intro z hz₁ w hz₂ he
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hz₁
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hz₂
    exact horizontal_ne_vertical _ _ _ _ (hi.trans (he.trans hj.symm))

theorem routes_disjoint_same_parent (D : Digits) {k : ℕ} (p : Lattice)
    {a b : Lane k} (hab : a ≠ b) :
    List.Disjoint (route D p a) (route D p b) := by
  intro z hz₁ hz₂
  rw [route, List.mem_append] at hz₁ hz₂
  rcases hz₁ with h₁ | h₁ <;> rcases hz₂ with h₂ | h₂ <;>
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h₁ <;> obtain ⟨j, hj⟩ := List.mem_ofFn.mp h₂
  · apply hab
    apply Lane.horizontal_injective
    have he := congrArg Prod.snd (hi.trans hj.symm)
    change 2*laneRow D p a = 2*laneRow D p b at he
    unfold laneRow at he
    omega
  · exact horizontal_ne_vertical _ _ _ _ (hi.trans hj.symm)
  · exact horizontal_ne_vertical _ _ _ _ (hj.trans hi.symm)
  · apply hab
    apply Lane.vertical_injective
    have he := congrArg Prod.fst (hi.trans hj.symm)
    change 2*laneCol D p a+1 = 2*laneCol D p b+1 at he
    unfold laneCol at he
    omega

theorem route_disjoint_reservoir (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k)
    (l : ℕ) (x : Lattice) (i : Fin (capacity l)) :
    reservoirCoord D l x i ∉ route D p a := by
  intro h
  rw [route, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨j, hj⟩ := List.mem_ofFn.mp h
    exact horizontal_ne_reservoir _ _ _ _ hj
  · obtain ⟨j, hj⟩ := List.mem_ofFn.mp h
    exact vertical_ne_reservoir _ _ _ _ hj

end Routes

namespace MomentBound

def majorant (C : ℝ) (k : ℕ) : ℝ :=
  C * ((k : ℝ)+3)^6 * (1/4 : ℝ)^k

theorem majorant_summable (C : ℝ) : Summable (majorant C) := by
  have h : ‖(1/4 : ℝ)‖ < 1 := by norm_num
  have hshift : Function.Injective (fun n : ℕ => n+3) := by
    intro m n he
    change m+3 = n+3 at he
    omega
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 6 h).comp_injective hshift
  convert hs.mul_left (64*C) using 1
  ext n
  simp [majorant, Function.comp_apply, Nat.cast_add, pow_add]
  ring

/-- Per-level bounds of the size supplied by the routing construction imply finite mean cost. -/
theorem lintegral_finite {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (cost : Ω → ℝ≥0∞) (charge : ℕ → Ω → ℝ≥0∞)
    (hc : ∀ k, AEMeasurable (charge k) μ) (C : ℝ)
    (hcost : cost ≤ fun s => ∑' k, charge k s)
    (hcharge : ∀ k, (∫⁻ s, charge k s ∂μ) ≤ ENNReal.ofReal (majorant C k)) :
    (∫⁻ s, cost s ∂μ) < ∞ := by
  calc
    _ ≤ ∫⁻ s, ∑' k, charge k s ∂μ := lintegral_mono hcost
    _ = ∑' k, ∫⁻ s, charge k s ∂μ := lintegral_tsum hc
    _ ≤ ∑' k, ENNReal.ofReal (majorant C k) := ENNReal.tsum_le_tsum hcharge
    _ < ∞ := (majorant_summable C).tsum_ofReal_lt_top

end MomentBound

namespace Grid

open PhysicsCommons.PC006508.Geometry

theorem side_dvd {k l : ℕ} (h : k ≤ l) : side k ∣ side l := by
  unfold side
  exact pow_dvd_pow 4 (by omega)

theorem half_side (k : ℕ) : side k / 2 = 2 ^ (2*k+9) := by
  rw [side_multiple, show 2*k+10 = 2*k+9+1 by omega, pow_succ]
  omega

theorem offset_coherent (D : Digits) {k l : ℕ} (h : k ≤ l) :
    Int.ModEq (side k : ℤ) (offset D l).1 (offset D k).1 ∧
      Int.ModEq (side k : ℤ) (offset D l).2 (offset D k).2 := by
  induction l, h using Nat.le_induction with
  | base => exact ⟨Int.ModEq.refl _, Int.ModEq.refl _⟩
  | succ l hkl ih =>
    have hdiv : (side k : ℤ) ∣ (side l : ℤ) := by exact_mod_cast side_dvd hkl
    rw [offset]
    refine ⟨?_, ?_⟩
    · apply Int.ModEq.trans _ ih.1
      have hm := Int.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left hdiv ((D.step l).1.val : ℤ))
      simpa only [Prod.fst_add, add_zero] using hm.add_left (offset D l).1
    · apply Int.ModEq.trans _ ih.2
      have hm := Int.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left hdiv ((D.step l).2.val : ℤ))
      simpa only [Prod.snd_add, add_zero] using hm.add_left (offset D l).2

end Grid

namespace Routes

open PhysicsCommons.PC006508.Geometry Grid

private theorem spacing_dvd_side (k : ℕ) : (spacing k : ℤ) ∣ (side k : ℤ) := by
  rw [spacing, side_multiple]
  exact_mod_cast pow_dvd_pow 2 (by omega : k+1 ≤ 2*k+10)

private theorem spacing_dvd_half (k l : ℕ) (h : k ≤ l) :
    (spacing k : ℤ) ∣ ((side l / 2 : ℕ) : ℤ) := by
  rw [spacing, half_side]
  exact_mod_cast pow_dvd_pow 2 (by omega : k+1 ≤ 2*l+9)

private theorem zero_mod_mul (d s v : ℤ) (h : d ∣ s) : Int.ModEq d (s*v) 0 :=
  Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h v)

private theorem mod_add_zero {d a b c : ℤ} (ha : Int.ModEq d a c) (hb : Int.ModEq d b 0) :
    Int.ModEq d (a+b) c := by simpa only [add_zero] using ha.add hb

private theorem zero_mod_add {d a b : ℤ} (ha : Int.ModEq d a 0) (hb : Int.ModEq d b 0) :
    Int.ModEq d (a+b) 0 := mod_add_zero ha hb

theorem laneRow_congruence (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) :
    Int.ModEq (spacing k : ℤ) (laneRow D p a) ((offset D (k+1)).2 + (2^k : ℕ)) := by
  unfold laneRow corner Lane.horizontal laneOffset
  simp only [Prod.snd_add, Nat.cast_add, Nat.cast_mul]
  have hc : Int.ModEq (spacing k : ℤ) ((side (k+1) : ℤ) * p.2) 0 :=
    zero_mod_mul _ _ _ ((spacing_dvd_side k).trans (by exact_mod_cast side_dvd (Nat.le_succ k)))
  have hr : Int.ModEq (spacing k : ℤ) ((a.row.val : ℤ) * side k) 0 := by
    rw [mul_comm]
    exact zero_mod_mul _ _ _ (spacing_dvd_side k)
  have hh := Int.modEq_zero_iff_dvd.mpr (spacing_dvd_half k k le_rfl)
  have ha : Int.ModEq (spacing k : ℤ) ((a.hIndex : ℤ) * spacing k) 0 := by
    rw [mul_comm]
    exact zero_mod_mul _ _ _ dvd_rfl
  have hf := mod_add_zero (mod_add_zero
    (mod_add_zero (Int.ModEq.refl (offset D (k+1)).2) hc) hr) hh
  have ht := mod_add_zero ((hf.add_right ((2^k : ℕ) : ℤ))) ha
  simpa only [add_assoc] using ht

theorem laneCol_congruence (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) :
    Int.ModEq (spacing k : ℤ) (laneCol D p a) ((offset D (k+1)).1 + (2^k : ℕ)) := by
  unfold laneCol corner Lane.vertical laneOffset
  simp only [Prod.fst_add, Nat.cast_add, Nat.cast_mul]
  have hc : Int.ModEq (spacing k : ℤ) ((side (k+1) : ℤ) * p.1) 0 :=
    zero_mod_mul _ _ _ ((spacing_dvd_side k).trans (by exact_mod_cast side_dvd (Nat.le_succ k)))
  have hh := Int.modEq_zero_iff_dvd.mpr (spacing_dvd_half k (k+1) (Nat.le_succ k))
  have ha : Int.ModEq (spacing k : ℤ) ((a.vIndex : ℤ) * spacing k) 0 := by
    rw [mul_comm]
    exact zero_mod_mul _ _ _ dvd_rfl
  have hf := mod_add_zero (mod_add_zero (Int.ModEq.refl (offset D (k+1)).1) hc) hh
  have ht := mod_add_zero ((hf.add_right ((2^k : ℕ) : ℤ))) ha
  simpa only [add_assoc] using ht

private theorem no_equal_residue (k l : ℕ) (hkl : k < l) {x A B : ℤ}
    (ho : Int.ModEq (spacing k : ℤ) B A)
    (hx : Int.ModEq (spacing k : ℤ) x (A + (2^k : ℕ)))
    (hy : Int.ModEq (spacing l : ℤ) x (B + (2^l : ℕ))) : False := by
  have hp : (spacing k : ℤ) ∣ ((2^l : ℕ) : ℤ) := by
    unfold spacing
    exact_mod_cast pow_dvd_pow 2 hkl
  have hsp : (spacing k : ℤ) ∣ (spacing l : ℤ) := by
    unfold spacing
    exact_mod_cast pow_dvd_pow 2 (by omega : k+1 ≤ l+1)
  have hA := mod_add_zero ho (Int.modEq_zero_iff_dvd.mpr hp)
  have h0 : Int.ModEq (spacing k : ℤ) (A + (2^k : ℕ)) (A + 0) := by
    simpa only [add_zero] using hx.symm.trans ((hy.of_dvd hsp).trans hA)
  have hab := Int.ModEq.add_left_cancel' A h0
  have hd : spacing k ∣ 2^k := by
    exact_mod_cast Int.modEq_zero_iff_dvd.mp hab
  have hlt : (2 : ℕ)^k < spacing k := by
    unfold spacing
    rw [pow_succ]
    have : 0 < (2 : ℕ)^k := by positivity
    omega
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (by positivity) hd)

theorem laneRow_ne_of_level_lt (D : Digits) {k l : ℕ} (hkl : k < l)
    (p q : Lattice) (a : Lane k) (b : Lane l) : laneRow D p a ≠ laneRow D q b := by
  intro he
  have ho := (offset_coherent D (show k+1 ≤ l+1 by omega)).2.of_dvd
    ((spacing_dvd_side k).trans (by exact_mod_cast side_dvd (Nat.le_succ k)))
  exact no_equal_residue k l hkl ho (laneRow_congruence D p a)
    (he.symm ▸ laneRow_congruence D q b)

theorem laneCol_ne_of_level_lt (D : Digits) {k l : ℕ} (hkl : k < l)
    (p q : Lattice) (a : Lane k) (b : Lane l) : laneCol D p a ≠ laneCol D q b := by
  intro he
  have ho := (offset_coherent D (show k+1 ≤ l+1 by omega)).1.of_dvd
    ((spacing_dvd_side k).trans (by exact_mod_cast side_dvd (Nat.le_succ k)))
  exact no_equal_residue k l hkl ho (laneCol_congruence D p a)
    (he.symm ▸ laneCol_congruence D q b)

theorem routes_disjoint_of_level_lt (D : Digits) {k l : ℕ} (hkl : k < l)
    (p q : Lattice) (a : Lane k) (b : Lane l) :
    List.Disjoint (route D p a) (route D q b) := by
  intro z hz₁ hz₂
  rw [route, List.mem_append] at hz₁ hz₂
  rcases hz₁ with h₁ | h₁ <;> rcases hz₂ with h₂ | h₂ <;>
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h₁ <;> obtain ⟨j, hj⟩ := List.mem_ofFn.mp h₂
  · apply laneRow_ne_of_level_lt D hkl p q a b
    have he := congrArg Prod.snd (hi.trans hj.symm)
    change 2*laneRow D p a = 2*laneRow D q b at he
    omega
  · exact horizontal_ne_vertical _ _ _ _ (hi.trans hj.symm)
  · exact horizontal_ne_vertical _ _ _ _ (hj.trans hi.symm)
  · apply laneCol_ne_of_level_lt D hkl p q a b
    have he := congrArg Prod.fst (hi.trans hj.symm)
    change 2*laneCol D p a+1 = 2*laneCol D q b+1 at he
    omega

theorem center_row_ne_of_level_lt (D : Digits) {k l : ℕ} (hkl : k < l)
    (a b : Lattice) : (center D k a).2 ≠ (center D l b).2 := by
  intro he
  have hk : Int.ModEq (side k : ℤ) (center D k a).2
      ((offset D k).2 + ((side k / 2 : ℕ) : ℤ)) := by
    unfold center corner
    simp only [Prod.snd_add]
    exact (mod_add_zero Int.ModEq.rfl (zero_mod_mul _ _ _ dvd_rfl)).add_right _
  have hs : (side k : ℤ) ∣ (side l : ℤ) := by exact_mod_cast side_dvd hkl.le
  have hh : (side k : ℤ) ∣ ((side l / 2 : ℕ) : ℤ) := by
    rw [side_multiple, half_side]
    exact_mod_cast pow_dvd_pow 2 (by omega : 2*k+10 ≤ 2*l+9)
  have hl : Int.ModEq (side k : ℤ) (center D l b).2 (offset D k).2 := by
    unfold center corner
    simp only [Prod.snd_add]
    exact mod_add_zero (mod_add_zero (offset_coherent D hkl.le).2
      (zero_mod_mul _ _ _ hs)) (Int.modEq_zero_iff_dvd.mpr hh)
  have h0 : Int.ModEq (side k : ℤ) ((offset D k).2 + ((side k / 2 : ℕ) : ℤ))
      ((offset D k).2 + 0) := by
    simpa only [add_zero] using hk.symm.trans (he.symm ▸ hl)
  have hz := Int.ModEq.add_left_cancel' (offset D k).2 h0
  have hd : side k ∣ side k / 2 := by exact_mod_cast Int.modEq_zero_iff_dvd.mp hz
  have hpow : 0 < side k / 2 := by rw [half_side]; positivity
  have hlt : side k / 2 < side k := by have := side_pos k; omega
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hpow hd)

theorem reservoir_ne_of_level_lt (D : Digits) {k l : ℕ} (hkl : k < l)
    (a b : Lattice) (i : Fin (capacity k)) (j : Fin (capacity l)) :
    reservoirCoord D k a i ≠ reservoirCoord D l b j := by
  intro h
  apply center_row_ne_of_level_lt D hkl a b
  have he := congrArg Prod.snd h
  change 2*(center D k a).2 + 1 = 2*(center D l b).2 + 1 at he
  omega

end Routes

namespace Placement

open PhysicsCommons.PC006508.Geometry Grid Routes

abbrev Flows := ∀ k : ℕ, Lattice → Fin (capacity k + 1)

abbrev Rail := Σ k : ℕ, Lattice × Lane k
abbrev ReservoirLabel := Σ k : ℕ, Lattice × Fin (capacity k)

def laneOf {k : ℕ} (j : Fin 16) (i : Fin (capacity k)) : Lane k :=
  ⟨⟨j.val % 4, by omega⟩, ⟨j.val / 4, by have := j.isLt; omega⟩, i⟩

@[simp] theorem laneOf_childIndex {k : ℕ} (j : Fin 16) (i : Fin (capacity k)) :
    (laneOf j i).childIndex = j.val := by unfold laneOf Lane.childIndex; simp only; omega

def childIndexOf (D : Digits) (k : ℕ) (x : Lattice) : Fin 16 := (exists_child D k x).choose

theorem child_childIndexOf (D : Digits) (k : ℕ) (x : Lattice) :
    child D k (parent D k x) (childIndexOf D k x) = x := (exists_child D k x).choose_spec

def site (D : Digits) (r : ReservoirLabel) : Lattice :=
  reservoirCoord D r.1 r.2.1 r.2.2

def outRail (D : Digits) (r : ReservoirLabel) : Rail :=
  ⟨r.1, parent D r.1 r.2.1, laneOf (childIndexOf D r.1 r.2.1) r.2.2⟩

def path (D : Digits) (r : Rail) : List Lattice :=
  route D r.2.1 r.2.2

def active (D : Digits) (F : Flows) (r : Rail) : Prop :=
  r.2.2.index.val < (F r.1 (sourceBlock D r.2.1 r.2.2)).val

def maxSlots : ℕ → ℕ
  | 0 => capacity 0
  | k+1 => capacity (k+1) + 16 * capacity k

def anchor (D : Digits) (k : ℕ) (x : Lattice) : Lattice :=
  reservoirCoord D k x ⟨0, capacity_pos k⟩

def pointAt (D : Digits) (k : ℕ) (x : Lattice) (i : ℕ) : Plane :=
  let z := anchor D k x
  ((z.1 : ℝ) + ((i : ℝ)+1) / ((maxSlots k : ℝ)+1), (z.2 : ℝ) + 1/4)

def incoming (D : Digits) (F : Flows) (k : ℕ) (p : Lattice) :
    List (Fin 16 × Fin (capacity k)) :=
  (List.finRange 16).flatMap fun j =>
    ((List.finRange (capacity k)).take (F k (child D k p j)).val).map ((j, ·))

def key (r : Rail) : Fin 16 × Fin (capacity r.1) :=
  (⟨r.2.2.childIndex, r.2.2.childIndex_lt⟩, r.2.2.index)

def arrive (D : Digits) (F : Flows) (r : Rail) : Plane :=
  pointAt D (r.1+1) r.2.1
    (capacity (r.1+1) - (F (r.1+1) r.2.1).val + (incoming D F r.1 r.2.1).idxOf (key r))

def leave (D : Digits) (F : Flows) (r : ReservoirLabel) : Plane :=
  if r.2.2.val < (F r.1 r.2.1).val then
    latticePoint ((path D (outRail D r)).headD (site D r))
  else
    pointAt D r.1 r.2.1 (r.2.2.val - (F r.1 r.2.1).val)

def stepAlong (D : Digits) (F : Flows) (r : Rail) (z : Lattice) : Plane :=
  match (path D r)[(path D r).idxOf z + 1]? with
  | some w => latticePoint w
  | none => arrive D F r

open Classical in
/-- Each labeled lattice site has a destination before applying the global shifts. -/
def destination (D : Digits) (F : Flows) (z : Lattice) : Plane :=
  if h : ∃ r : ReservoirLabel, site D r = z then leave D F h.choose
  else if h : ∃ r : Rail, active D F r ∧ z ∈ path D r then stepAlong D F h.choose z
  else latticePoint z

theorem sourceBlock_outRail (D : Digits) (r : ReservoirLabel) :
    sourceBlock D (outRail D r).2.1 (outRail D r).2.2 = r.2.1 := by
  change child D r.1 (parent D r.1 r.2.1) (key (outRail D r)).1 = r.2.1
  have hindex : (key (outRail D r)).1 =
      childIndexOf D r.1 r.2.1 := Fin.ext (laneOf_childIndex _ _)
  rw [hindex, child_childIndexOf]

theorem incoming_length (D : Digits) (F : Flows) (k : ℕ) (p : Lattice) :
    (incoming D F k p).length = ∑ j : Fin 16, (F k (child D k p j)).val := by
  simp only [incoming, List.length_flatMap, List.length_map, List.length_take, List.length_finRange,
    Nat.min_eq_left (Nat.le_of_lt_succ (Fin.isLt (F k (child D k p _))))]
  rw [← List.ofFn_eq_map, List.sum_ofFn]

end Placement

namespace Trial

open RandomOffsets Placement

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : MeasurableSpace TwoAdic := borel TwoAdic

abbrev Edge := ℕ × Lattice
abbrev EdgeValue (id : Edge) := Fin (Geometry.capacity id.1 + 1)
abbrev EdgeField := (id : Edge) → EdgeValue id
abbrev ShiftPhase := Fin 2 × Fin 2

abbrev Environment := (TwoAdic × TwoAdic) × ShiftPhase × EdgeField
abbrev Source := Plane × Environment

def flowsOf (F : EdgeField) : Flows := fun k x => F (k, x)

def phaseAsLattice (phase : ShiftPhase) : Lattice := (phase.1.val, phase.2.val)

def displacement (g : Environment) (z : Lattice) : Plane :=
  let w := z - phaseAsLattice g.2.1
  destination (digits g.1) (flowsOf g.2.2) w - latticePoint w

def sample (s : Source) : MatchingSample := (s.1, displacement s.2)

def phaseLaw : Measure ShiftPhase := Measure.uniformOfFinset Finset.univ

def edgeLaw : Measure EdgeField := FiniteProduct.law

instance : IsProbabilityMeasure edgeLaw := by
  unfold edgeLaw FiniteProduct.law
  infer_instance

def environmentLaw : Measure Environment := (haar.prod haar).prod (phaseLaw.prod edgeLaw)

def cellLaw : Measure Plane := (volume : Measure Plane).restrict unitCell

instance : IsProbabilityMeasure cellLaw := by
  constructor
  rw [cellLaw, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, unitCell]
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) _ = 1
  rw [Measure.prod_prod, Real.volume_Ico]
  norm_num

def sourceLaw : Measure Source := cellLaw.prod environmentLaw

/-- The candidate joint law consists of the uniform continuous shift and the labeled displacements. -/
def matchingLaw : Measure MatchingSample := sourceLaw.map sample

end Trial

namespace Grid

open PhysicsCommons.PC006508.Geometry

def tile (D : Digits) (k : ℕ) (p : Lattice) : Set Lattice :=
  Set.Ico (corner D k p).1 ((corner D k p).1 + side k) ×ˢ
    Set.Ico (corner D k p).2 ((corner D k p).2 + side k)

private theorem stripe_unique {o s a b z : ℤ} (hs : 0 ≤ s)
    (ha : z ∈ Set.Ico (o+s*a) (o+s*a+s))
    (hb : z ∈ Set.Ico (o+s*b) (o+s*b+s)) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have he : s*(a+1) ≤ s*b := mul_le_mul_of_nonneg_left (by omega) hs
    rw [mul_add, mul_one] at he
    have := ha.2
    have := hb.1
    omega
  · exact h
  · have he : s*(b+1) ≤ s*a := mul_le_mul_of_nonneg_left (by omega) hs
    rw [mul_add, mul_one] at he
    have := hb.2
    have := ha.1
    omega

theorem tile_unique (D : Digits) {k : ℕ} {p q z : Lattice}
    (hp : z ∈ tile D k p) (hq : z ∈ tile D k q) : p = q := by
  apply Prod.ext
  · exact stripe_unique (by positivity) hp.1 hq.1
  · exact stripe_unique (by positivity) hp.2 hq.2

end Grid

namespace Routes

open PhysicsCommons.PC006508.Geometry Grid

theorem reservoir_in_tile (D : Digits) (k : ℕ) (x : Lattice) (i : Fin (capacity k)) :
    ((center D k x).1 + i.val, (center D k x).2) ∈ tile D k x := by
  have hcap : capacity k ≤ side k / 2 := by
    have hs : 0 < spacing k := by unfold spacing; positivity
    exact (by nlinarith [Nat.one_le_iff_ne_zero.mpr hs.ne'] :
      capacity k ≤ 16 * capacity k * spacing k).trans (lane_extent k)
  have hlt := i.isLt
  have hpos := side_pos k
  unfold tile center
  simp only [Prod.fst_add, Prod.snd_add, Set.mem_prod, Set.mem_Ico]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem reservoir_injective (D : Digits) (k : ℕ) {x y : Lattice} {i j : Fin (capacity k)}
    (h : reservoirCoord D k x i = reservoirCoord D k y j) : x = y ∧ i = j := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change 2*((center D k x).1+i.val) = 2*((center D k y).1+j.val) at hx
  change 2*(center D k x).2+1 = 2*(center D k y).2+1 at hy
  have hxy : ((center D k x).1+i.val, (center D k x).2) =
      ((center D k y).1+j.val, (center D k y).2) := Prod.ext (by omega) (by omega)
  have hb := tile_unique D (reservoir_in_tile D k x i) (hxy.symm ▸ reservoir_in_tile D k y j)
  subst y
  exact ⟨rfl, Fin.ext (by omega)⟩

theorem center_in_tile (D : Digits) (k : ℕ) (p : Lattice) :
    center D k p ∈ tile D k p := by
  have h := side_pos k
  unfold center tile
  simp only [Set.mem_prod, Set.mem_Ico, Prod.fst_add, Prod.snd_add]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem lane_intersection_in_parent (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) :
    (laneCol D p a, laneRow D p a) ∈ tile D (k+1) p := by
  have hv := a.vertical_in_parent
  have hh := a.horizontal_in_child.2
  have har := a.row.isLt
  have hmul : (a.row.val+1) * side k ≤ 4*side k := Nat.mul_le_mul_right _ (by omega)
  have hhor : a.horizontal < side (k+1) := by rw [side_succ]; exact hh.trans_le hmul
  unfold laneCol laneRow tile
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem source_center_in_parent (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) :
    center D k (sourceBlock D p a) ∈ tile D (k+1) p := by
  unfold tile center sourceBlock
  rw [corner_child]
  simp only [Set.mem_prod, Set.mem_Ico, Prod.fst_add, Prod.snd_add]
  have hpos : (0 : ℤ) < side k := by exact_mod_cast side_pos k
  have hh : ((side k / 2 : ℕ) : ℤ) < side k := by omega
  have hidx := a.childIndex_lt
  have hidx' : (a.childIndex : ℤ) < 16 := by exact_mod_cast hidx
  have hm : (a.childIndex : ℤ) % 4 ≤ 3 := by omega
  have hd : (a.childIndex : ℤ) / 4 ≤ 3 := by omega
  have hm0 : 0 ≤ (a.childIndex : ℤ) % 4 := by omega
  have hd0 : 0 ≤ (a.childIndex : ℤ) / 4 := by omega
  rw [side_succ, Nat.cast_mul, Nat.cast_ofNat]
  have hh0 : (0 : ℤ) ≤ ((side k / 2 : ℕ) : ℤ) := by positivity
  constructor <;> constructor <;>
    nlinarith [mul_nonneg hpos.le hm0, mul_nonneg hpos.le hd0,
      mul_nonneg hpos.le (sub_nonneg.mpr hm), mul_nonneg hpos.le (sub_nonneg.mpr hd)]

private theorem interval_between {a b t lo hi : ℤ} (ht : t ∈ Set.Icc (min a b) (max a b))
    (ha : a ∈ Set.Ico lo hi) (hb : b ∈ Set.Ico lo hi) : t ∈ Set.Ico lo hi :=
  ⟨(le_min ha.1 hb.1).trans ht.1, ht.2.trans_lt (max_lt ha.2 hb.2)⟩

theorem route_in_parent (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) {z : Lattice}
    (hz : z ∈ route D p a) :
    (z.1 / 2, z.2 / 2) ∈ tile D (k+1) p := by
  rw [route, List.mem_append] at hz
  have ha := source_center_in_parent D p a
  have hi := lane_intersection_in_parent D p a
  have hp := center_in_tile D (k+1) p
  rcases hz with hz | hz
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    have hw := walk_mem i.isLt
    change (2 * walk _ _ i.val / 2, 2 * laneRow D p a / 2) ∈ _
    have hdiv (v : ℤ) : (2*v) / 2 = v := by omega
    rw [hdiv, hdiv]
    exact ⟨interval_between hw ha.1 hi.1, hi.2⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    have hw := walk_mem i.isLt
    change ((2 * laneCol D p a + 1) / 2, (2 * walk _ _ i.val + 1) / 2) ∈ _
    have hdiv (v : ℤ) : (2*v+1) / 2 = v := by omega
    rw [hdiv, hdiv]
    exact ⟨hi.1, interval_between hw hi.2 hp.2⟩

theorem route_disjoint_other_parent (D : Digits) {k : ℕ} {p q : Lattice} (hpq : p ≠ q)
    (a b : Lane k) : List.Disjoint (route D p a) (route D q b) := by
  intro z ha hb
  exact hpq (tile_unique D (route_in_parent D p a ha) (route_in_parent D q b hb))

end Routes

namespace Placement

open PhysicsCommons.PC006508.Geometry Grid Routes

theorem incoming_nodup (D : Digits) (F : Flows) (k : ℕ) (p : Lattice) :
    (incoming D F k p).Nodup := by
  unfold incoming
  apply List.nodup_flatMap.mpr
  refine ⟨?_, ?_⟩
  · intro j _
    apply List.Nodup.map (Function.LeftInverse.injective
      (g := Prod.snd) (fun _ => rfl))
    exact (List.nodup_finRange _).sublist (List.take_sublist _ _)
  · apply (List.nodup_finRange 16).imp
    intro a b hab x ha hb
    obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hb
    exact hab (congrArg Prod.fst (hi.trans hj.symm))

theorem incoming_mem (D : Digits) (F : Flows) {k : ℕ} {p : Lattice}
    (j : Fin 16) (i : Fin (capacity k)) :
    (j,i) ∈ incoming D F k p ↔ i.val < (F k (child D k p j)).val := by
  constructor
  · intro hm
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
    injection he with hea heb
    subst a
    subst b
    simpa only [List.idxOf_finRange] using
      (List.mem_take_iff_idxOf_lt (List.mem_finRange i)).mp hb
  · intro hlt
    apply List.mem_flatMap.mpr
    refine ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨i, ?_, rfl⟩⟩
    apply (List.mem_take_iff_idxOf_lt (List.mem_finRange i)).mpr
    simpa only [List.idxOf_finRange] using hlt

theorem key_mem_incoming (D : Digits) (F : Flows) (r : Rail) (hr : active D F r) :
    key r ∈ incoming D F r.1 r.2.1 :=
  (incoming_mem D F (key r).1 (key r).2).mpr hr

theorem incoming_length_le (D : Digits) (F : Flows) (k : ℕ) (p : Lattice) :
    (incoming D F k p).length ≤ 16 * capacity k := by
  rw [incoming_length]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 16))) (fun j _ =>
    Nat.le_of_lt_succ (F k (child D k p j)).isLt)
  simpa using h

theorem arrive_slot_lt (D : Digits) (F : Flows) (r : Rail) (hr : active D F r) :
    capacity (r.1+1) - (F (r.1+1) r.2.1).val + (incoming D F r.1 r.2.1).idxOf (key r) <
      maxSlots (r.1+1) := by
  have hi := List.idxOf_lt_length_iff.mpr (key_mem_incoming D F r hr)
  have hb := incoming_length_le D F r.1 r.2.1
  rw [maxSlots]
  omega

end Placement

namespace Trial

open PhysicsCommons.PC006508.Geometry Grid AncestorCounts

def startBlock (D : Digits) : Lattice :=
  (-(offset D 0).1 / side 0, -(offset D 0).2 / side 0)

def chainBlock (D : Digits) (k : ℕ) : Lattice :=
  ancestors (hierarchy D) (startBlock D) k

def chainPerm (D : Digits) (e : Edge) : Equiv.Perm (EdgeValue e) :=
  if e.2 = chainBlock D e.1 then finRotate (capacity e.1 + 1) else Equiv.refl _

def rotate (D : Digits) (F : EdgeField) : EdgeField :=
  fun e => chainPerm D e (F e)

theorem rotate_preserving (D : Digits) : MeasurePreserving (rotate D) edgeLaw edgeLaw :=
  FiniteProduct.law_perm (chainPerm D)

def atCapacity (D : Digits) (k : ℕ) : Set EdgeField :=
  {F | F (k,chainBlock D k) = Fin.last (capacity k)}

def good (D : Digits) : Set EdgeField := (⋃ k, atCapacity D k)ᶜ

theorem good_pos (D : Digits) : 0 < edgeLaw (good D) := by
  apply CapacityProbability.capacity_good edgeLaw (atCapacity D)
  · intro k
    exact measurable_pi_apply (k,chainBlock D k) (measurableSet_singleton _)
  · intro k
    have h := FiniteProduct.law_eval_singleton (A := EdgeValue)
      (k,chainBlock D k) (Fin.last (capacity k))
    simpa [atCapacity, edgeLaw, EdgeValue] using h.le

theorem rotate_increments (D : Digits) (F : EdgeField) (hf : F ∈ good D) (k : ℕ) (x : Lattice) :
    ((rotate D F) (k,x)).val =
      increment (hierarchy D) (startBlock D) (fun l y => (F (l,y)).val) k x := by
  classical
  by_cases hx : x = chainBlock D k
  · have hb : F (k,chainBlock D k) ≠ Fin.last (capacity k) :=
      fun h => hf (Set.mem_iUnion.mpr ⟨k,h⟩)
    have hlt : (F (k,chainBlock D k)).val < capacity k := by
      have hle := Nat.le_of_lt_succ (F (k,chainBlock D k)).isLt
      exact lt_of_le_of_ne hle (fun h => hb (Fin.ext h))
    subst x
    simpa [rotate, chainPerm, increment, chainBlock] using congrArg Fin.val (finRotate_of_lt hlt)
  · have hx' : x ≠ ancestors (hierarchy D) (startBlock D) k := hx
    simp [rotate, chainPerm, increment, chainBlock, hx']

theorem rotate_preserves_upper_counts (D : Digits) (F : EdgeField) (hf : F ∈ good D)
    (k : ℕ) (x : Lattice) :
    count (hierarchy D) (fun l y => (rotate D F (l,y)).val) (k+1) x =
      count (hierarchy D) (fun l y => (F (l,y)).val) (k+1) x := by
  simp_rw [rotate_increments D F hf]
  exact count_increment_succ (hierarchy D) (startBlock D) _ k x

open Classical in
theorem rotate_reduces_start_count (D : Digits) (F : EdgeField) (hf : F ∈ good D)
    (x : Lattice) :
    count (hierarchy D) (fun l y => (rotate D F (l,y)).val) 0 x =
      count (hierarchy D) (fun l y => (F (l,y)).val) 0 x -
        (if x = startBlock D then 1 else 0) := by
  simp_rw [rotate_increments D F hf]
  by_cases h : x = startBlock D <;>
    simpa [h] using count_increment_zero (hierarchy D) (startBlock D)
      (fun l y => (F (l,y)).val) x

end Trial

namespace Placement

open PhysicsCommons.PC006508.Geometry Grid Routes

theorem site_injective (D : Digits) : Function.Injective (site D) := by
  rintro ⟨k,x,i⟩ ⟨l,y,j⟩ h
  rcases lt_trichotomy k l with hl | he | hg
  · exact (reservoir_ne_of_level_lt D hl x y i j h).elim
  · subst l
    obtain ⟨hxy, hij⟩ := reservoir_injective D k h
    change x = y at hxy
    change i = j at hij
    subst y
    subst j
    rfl
  · exact (reservoir_ne_of_level_lt D hg y x j i h.symm).elim

theorem route_address_unique (D : Digits) {r s : Rail} {z : Lattice}
    (hr : z ∈ path D r) (hs : z ∈ path D s) : r = s := by
  rcases r with ⟨k,p,a⟩
  rcases s with ⟨l,q,b⟩
  rcases lt_trichotomy k l with hl | he | hg
  · exact (routes_disjoint_of_level_lt D hl p q a b hr hs).elim
  · subst l
    have he : p = q := by
      by_contra h
      exact route_disjoint_other_parent D h a b hr hs
    subst q
    have hab : a = b := by
      by_contra hh
      exact routes_disjoint_same_parent D p hh hr hs
    subst b
    rfl
  · exact (routes_disjoint_of_level_lt D hg q p b a hs hr).elim

theorem destination_at_site (D : Digits) (F : Flows) (r : ReservoirLabel) :
    destination D F (site D r) = leave D F r := by
  classical
  let h : ∃ t : ReservoirLabel, site D t = site D r := ⟨r,rfl⟩
  unfold destination
  rw [dif_pos h, site_injective D h.choose_spec]

theorem destination_at_active_path (D : Digits) (F : Flows) (r : Rail) (z : Lattice)
    (hr : active D F r) (hz : z ∈ path D r) :
    destination D F z = stepAlong D F r z := by
  classical
  have hn : ¬ ∃ t : ReservoirLabel, site D t = z := by
    rintro ⟨t,rfl⟩
    exact route_disjoint_reservoir D r.2.1 r.2.2 t.1 t.2.1 t.2.2 hz
  let h : ∃ r' : Rail, active D F r' ∧ z ∈ path D r' := ⟨r, hr, hz⟩
  unfold destination
  rw [dif_neg hn, dif_pos h, route_address_unique D h.choose_spec.2 hz]

theorem destination_at_idle (D : Digits) (F : Flows) (z : Lattice)
    (h₁ : ¬ ∃ r : ReservoirLabel, site D r = z)
    (h₂ : ¬ ∃ r : Rail, active D F r ∧ z ∈ path D r) :
    destination D F z = latticePoint z := by
  unfold destination
  rw [dite_eq_right h₁, dite_eq_right h₂]

def sourceLabel (D : Digits) (r : Rail) : ReservoirLabel :=
  ⟨r.1, sourceBlock D r.2.1 r.2.2, r.2.2.index⟩

theorem sourceLabel_outRail (D : Digits) (s : ReservoirLabel) :
    sourceLabel D (outRail D s) = s := by
  rcases s with ⟨k,x,j⟩
  have h := sourceBlock_outRail D ⟨k,x,j⟩
  change sourceBlock D (parent D k x) (laneOf (childIndexOf D k x) j) = x at h
  change (⟨k, sourceBlock D (parent D k x) (laneOf (childIndexOf D k x) j), j⟩ :
    ReservoirLabel) = _
  rw [h]

theorem lane_key_inverse {k : ℕ} (a : Lane k) :
    laneOf ⟨a.childIndex, a.childIndex_lt⟩ a.index = a := by
  rcases a with ⟨i,j,n⟩
  have hi := i.isLt
  have hj := j.isLt
  have h₁ : ((4*j.val + i.val) % 4) = i.val := by omega
  have h₂ : ((4*j.val + i.val) / 4) = j.val := by omega
  have hcol : (laneOf (k := k) ⟨4*j.val+i.val, by omega⟩ n).col = i := Fin.ext h₁
  have hrow : (laneOf (k := k) ⟨4*j.val+i.val, by omega⟩ n).row = j := Fin.ext h₂
  change (⟨(laneOf (k := k) ⟨4*j.val+i.val, by omega⟩ n).col,
    (laneOf (k := k) ⟨4*j.val+i.val, by omega⟩ n).row, n⟩ : Lane k) = ⟨i,j,n⟩
  rw [hcol, hrow]

theorem outRail_sourceLabel (D : Digits) (r : Rail) :
    outRail D (sourceLabel D r) = r := by
  rcases r with ⟨k,p,a⟩
  let j : Fin 16 := ⟨a.childIndex, a.childIndex_lt⟩
  let x := child D k p j
  have hp : parent D k x = p := parent_child D k p j
  have hi : childIndexOf D k x = j := by
    apply child_injective D k p
    simpa only [hp] using child_childIndexOf D k x
  change (⟨k,parent D k x,laneOf (childIndexOf D k x) a.index⟩ : Rail) = _
  rw [hp, hi, lane_key_inverse]

theorem active_outRail (D : Digits) (F : Flows) (s : ReservoirLabel) :
    active D F (outRail D s) ↔ s.2.2.val < (F s.1 s.2.1).val := by
  unfold active
  rw [sourceBlock_outRail]
  rfl

def remaining (F : Flows) (k : ℕ) (x : Lattice) : ℕ :=
  capacity k - (F k x).val

def occupied (D : Digits) (F : Flows) : ℕ → Lattice → ℕ
  | 0, x => remaining F 0 x
  | k+1, x => remaining F (k+1) x + (incoming D F k x).length

theorem occupied_le_maxSlots (D : Digits) (F : Flows) (k : ℕ) (x : Lattice) :
    occupied D F k x ≤ maxSlots k := by
  cases k with
  | zero => exact Nat.sub_le _ _
  | succ k =>
    exact Nat.add_le_add (Nat.sub_le _ _) (incoming_length_le D F k x)

theorem occupied_eq_count (D : Digits) (F : Flows) (k : ℕ) (x : Lattice) :
    (occupied D F k x : ℤ) =
      AncestorCounts.count (hierarchy D) (fun l y => (F l y).val) k x := by
  have hf (l : ℕ) (y : Lattice) : (F l y).val ≤ capacity l :=
    Nat.le_of_lt_succ (F l y).isLt
  cases k with
  | zero => simp [occupied, remaining, AncestorCounts.count, Nat.cast_sub (hf _ _)]
  | succ k =>
    simp only [occupied, remaining, AncestorCounts.count, incoming_length, Nat.cast_add,
      Nat.cast_sub (hf _ _), Nat.cast_sum, hierarchy]

theorem path_not_nil (D : Digits) (r : Rail) : path D r ≠ [] := by
  intro h
  have hh := congrArg List.length h
  simp [path, route, horizontalWalk, verticalWalk] at hh

theorem path_nodup (D : Digits) (r : Rail) : (path D r).Nodup := route_nodup _ _ _

theorem path_at (D : Digits) (r : Rail) (i : Fin (path D r).length) :
    ((path D r).idxOf ((path D r)[i.val])) = i.val :=
  (path_nodup D r).idxOf_getElem i i.isLt

theorem pointAt_in_cell (D : Digits) (k : ℕ) (x : Lattice) {i : ℕ} (hi : i < maxSlots k) :
    pointAt D k x i ∈ Slots.cellAt (anchor D k x) :=
  Slots.slot_mem (anchor D k x) (maxSlots k) ⟨i,hi⟩

theorem anchor_eq_iff (D : Digits) {k l : ℕ} {x y : Lattice}
    (h : anchor D k x = anchor D l y) : k = l ∧ x = y := by
  have he : (⟨k,x,⟨0,capacity_pos k⟩⟩ : ReservoirLabel) = ⟨l,y,⟨0,capacity_pos l⟩⟩ :=
    site_injective D h
  exact ⟨congrArg Sigma.fst he, congrArg (fun q : ReservoirLabel => q.2.1) he⟩

abbrev FreeSite (D : Digits) := {z : Lattice // ¬ ∃ r : ReservoirLabel, site D r = z}
abbrev OccupiedSlot (D : Digits) (F : Flows) := Σ k : ℕ, Σ x : Lattice, Fin (occupied D F k x)
abbrev Address (D : Digits) (F : Flows) := FreeSite D ⊕ OccupiedSlot D F

def render (D : Digits) (F : Flows) : Address D F → Plane
  | .inl z => latticePoint z.val
  | .inr ⟨k,x,i⟩ => pointAt D k x i.val

theorem integerPart_latticePoint (z : Lattice) : integerPart (latticePoint z) = z := by
  simp [integerPart, latticePoint]

theorem render_injective (D : Digits) (F : Flows) : Function.Injective (render D F) := by
  rintro (z | ⟨k,x,i⟩) (w | ⟨l,y,j⟩) h
  · have he := congrArg integerPart h
    simp only [render, integerPart_latticePoint] at he
    exact congrArg Sum.inl (Subtype.ext he)
  · have hz : z.val = anchor D l y := by
      have he := congrArg integerPart h
      simpa only [render, integerPart_latticePoint,
        Slots.floor_of_mem (pointAt_in_cell D l y (j.isLt.trans_le (occupied_le_maxSlots D F l y)))] using he
    exact (z.property ⟨⟨l,y,⟨0,capacity_pos l⟩⟩,hz.symm⟩).elim
  · have hz : w.val = anchor D k x := by
      have he := congrArg integerPart h.symm
      simpa only [render, integerPart_latticePoint,
        Slots.floor_of_mem (pointAt_in_cell D k x (i.isLt.trans_le (occupied_le_maxSlots D F k x)))] using he
    exact (w.property ⟨⟨k,x,⟨0,capacity_pos k⟩⟩,hz.symm⟩).elim
  · have hi := i.isLt.trans_le (occupied_le_maxSlots D F k x)
    have hj := j.isLt.trans_le (occupied_le_maxSlots D F l y)
    have ha : anchor D k x = anchor D l y := by
      simpa [render, Slots.floor_of_mem (pointAt_in_cell D k x hi),
        Slots.floor_of_mem (pointAt_in_cell D l y hj)] using congrArg integerPart h
    obtain ⟨hkl,hxy⟩ := anchor_eq_iff D ha
    subst l
    subst y
    change Slots.slot (anchor D k x) (maxSlots k) ⟨i.val,hi⟩ =
      Slots.slot (anchor D k x) (maxSlots k) ⟨j.val,hj⟩ at h
    have he := Slots.slot_injective (anchor D k x) (maxSlots k) h
    have hv := congrArg (fun t : Fin (maxSlots k) => t.val) he
    have hij : i = j := Fin.ext hv
    subst j
    rfl

def pathFree (D : Digits) (r : Rail) (i : Fin (path D r).length) : FreeSite D :=
  ⟨(path D r)[i.val], by
    rintro ⟨s,hs⟩
    have hm : site D s ∈ path D r := by rw [hs]; exact List.getElem_mem i.isLt
    exact route_disjoint_reservoir D r.2.1 r.2.2 s.1 s.2.1 s.2.2 hm⟩

def pathStart (D : Digits) (r : Rail) : Fin (path D r).length :=
  ⟨0, List.length_pos_iff.mpr (path_not_nil D r)⟩

def pathLast (D : Digits) (r : Rail) : Fin (path D r).length :=
  ⟨(path D r).length-1, by have := (pathStart D r).isLt; omega⟩

open Classical in
def freeOrigin (D : Digits) (F : Flows) (z : FreeSite D) : Lattice :=
  if h : ∃ r, active D F r ∧ z.val ∈ path D r then
    let r := h.choose
    let i := (path D r).idxOf z.val
    if hi : 0 < i then
      (path D r)[i-1]'((Nat.sub_le _ _).trans_lt (List.idxOf_lt_length_iff.mpr h.choose_spec.2))
    else site D (sourceLabel D r)
  else z.val

theorem freeOrigin_idle (D : Digits) (F : Flows) (z : FreeSite D)
    (h : ¬ ∃ r, active D F r ∧ z.val ∈ path D r) :
    freeOrigin D F z = z.val := by
  unfold freeOrigin
  rw [dite_eq_right h]

theorem freeOrigin_rail (D : Digits) (F : Flows) (r : Rail) (ha : active D F r)
    (i : Fin (path D r).length) :
    freeOrigin D F (pathFree D r i) =
      if hi : 0 < i.val then (path D r)[i.val-1]'(by have := i.isLt; omega)
      else site D (sourceLabel D r) := by
  classical
  let h : ∃ q, active D F q ∧ (pathFree D r i).val ∈ path D q :=
    ⟨r,ha,List.getElem_mem i.isLt⟩
  have hr : h.choose = r := route_address_unique D h.choose_spec.2 (List.getElem_mem i.isLt)
  unfold freeOrigin
  rw [dite_eq_left h]
  have he : (path D h.choose).idxOf (pathFree D r i).val = i.val := by
    rw [hr]
    exact path_at D r i
  split_ifs with hp hq <;> first | omega | simp_all

def retainedLabel (F : Flows) (k : ℕ) (x : Lattice) (i : ℕ)
    (hi : i < remaining F k x) : ReservoirLabel :=
  ⟨k,x,⟨(F k x).val+i, by
    have hl := Nat.le_of_lt_succ (F k x).isLt
    unfold remaining at hi
    omega⟩⟩

def incomingRail (D : Digits) (F : Flows) (k : ℕ) (x : Lattice) (i : ℕ)
    (hi : i < (incoming D F k x).length) : Rail :=
  let a := (incoming D F k x)[i]
  ⟨k,x,laneOf a.1 a.2⟩

theorem incomingRail_key (D : Digits) (F : Flows) (k : ℕ) (x : Lattice) (i : ℕ)
    (hi : i < (incoming D F k x).length) :
    key (incomingRail D F k x i hi) = (incoming D F k x)[i] := by
  unfold key incomingRail
  apply Prod.ext
  · exact Fin.ext (laneOf_childIndex _ _)
  · rfl

theorem incomingRail_active (D : Digits) (F : Flows) (k : ℕ) (x : Lattice) (i : ℕ)
    (hi : i < (incoming D F k x).length) : active D F (incomingRail D F k x i hi) := by
  let r := incomingRail D F k x i hi
  have hm : key r ∈ incoming D F k x := by
    rw [incomingRail_key]
    exact List.getElem_mem hi
  exact (incoming_mem D F (key r).1 (key r).2).mp hm

def storedOrigin (D : Digits) (F : Flows) (s : OccupiedSlot D F) : Lattice :=
  match s with
  | ⟨0,x,i⟩ => site D (retainedLabel F 0 x i.val i.isLt)
  | ⟨k+1,x,i⟩ =>
    if hi : i.val < remaining F (k+1) x then site D (retainedLabel F (k+1) x i.val hi)
    else
      let r := incomingRail D F k x (i.val - remaining F (k+1) x)
        (by have ht := i.isLt; change i.val < remaining F (k+1) x +
              (incoming D F k x).length at ht; omega)
      (pathFree D r (pathLast D r)).val

def origin (D : Digits) (F : Flows) : Address D F → Lattice
  | .inl z => freeOrigin D F z
  | .inr s => storedOrigin D F s

theorem destination_path_first (D : Digits) (F : Flows) (r : Rail) (ha : active D F r) :
    destination D F (site D (sourceLabel D r)) =
      latticePoint (pathFree D r (pathStart D r)).val := by
  rw [destination_at_site, leave]
  have he := (active_outRail D F (sourceLabel D r)).mp (by
    rwa [outRail_sourceLabel])
  rw [ite_eq_left he, outRail_sourceLabel]
  have hl : ∀ (L : List Lattice) (h : 0 < L.length) (z : Lattice),
      L.headD z = L[0] := by intro L; cases L <;> simp
  exact congrArg latticePoint (hl _ (pathStart D r).isLt _)

theorem destination_path_step (D : Digits) (F : Flows) (r : Rail) (ha : active D F r)
    (i : Fin (path D r).length) (hi : i.val+1 < (path D r).length) :
    destination D F (pathFree D r i).val = latticePoint (pathFree D r ⟨i.val+1,hi⟩).val := by
  change destination D F ((path D r)[i.val]) = _
  rw [destination_at_active_path D F r _ ha (List.getElem_mem i.isLt)]
  unfold stepAlong
  change (match (path D r)[(path D r).idxOf ((path D r)[i.val]) + 1]? with
    | some w => latticePoint w
    | none => arrive D F r) = _
  rw [path_at D r i, List.getElem?_eq_getElem hi]
  rfl

theorem destination_path_last (D : Digits) (F : Flows) (r : Rail) (ha : active D F r) :
    destination D F (pathFree D r (pathLast D r)).val = arrive D F r := by
  change destination D F ((path D r)[(pathLast D r).val]) = _
  rw [destination_at_active_path D F r _ ha (List.getElem_mem (pathLast D r).isLt)]
  unfold stepAlong
  have hstep : (path D r).idxOf (pathFree D r (pathLast D r)).val + 1 = (path D r).length := by
    change (path D r).idxOf ((path D r)[(pathLast D r).val]) + 1 = _
    rw [path_at D r (pathLast D r)]
    have hp := (pathStart D r).isLt
    change (path D r).length-1+1 = _
    omega
  change (match (path D r)[(path D r).idxOf (pathFree D r (pathLast D r)).val + 1]? with
    | some w => latticePoint w
    | none => arrive D F r) = _
  rw [hstep, List.getElem?_eq_none (by omega)]

theorem destination_retained (D : Digits) (F : Flows) (k : ℕ) (x : Lattice)
    (i : ℕ) (hi : i < remaining F k x) :
    destination D F (site D (retainedLabel F k x i hi)) = pointAt D k x i := by
  rw [destination_at_site]
  simp [leave, retainedLabel, show ¬ (F k x).val+i < (F k x).val by omega]

theorem destination_incoming (D : Digits) (F : Flows) (k : ℕ) (x : Lattice)
    (i : ℕ) (hi : i < (incoming D F k x).length) :
    let r := incomingRail D F k x i hi
    destination D F (pathFree D r (pathLast D r)).val =
      pointAt D (k+1) x (remaining F (k+1) x+i) := by
  intro r
  rw [destination_path_last D F r (incomingRail_active D F k x i hi)]
  change pointAt D (k+1) x
    (remaining F (k+1) x + (incoming D F k x).idxOf (key (incomingRail D F k x i hi))) = _
  erw [incomingRail_key, (incoming_nodup D F k x).idxOf_getElem i hi]

theorem remaining_le_occupied (D : Digits) (F : Flows) (k : ℕ) (x : Lattice) :
    remaining F k x ≤ occupied D F k x := by
  cases k <;> simp [occupied]

theorem storedOrigin_retained (D : Digits) (F : Flows) {k : ℕ} {x : Lattice}
    (i : Fin (occupied D F k x)) (h : i.val < remaining F k x) :
    storedOrigin D F ⟨k,x,i⟩ = site D (retainedLabel F k x i h) := by
  cases k with
  | zero => rfl
  | succ k => simp [storedOrigin, h]

theorem storedOrigin_incoming (D : Digits) (F : Flows) {k : ℕ} {x : Lattice}
    (i : Fin (occupied D F (k+1) x)) (h : remaining F (k+1) x ≤ i.val) :
    storedOrigin D F ⟨k+1,x,i⟩ =
      (pathFree D (incomingRail D F k x (i.val-remaining F (k+1) x)
          (by have hh := i.isLt; change i.val < remaining F (k+1) x +
              (incoming D F k x).length at hh; omega))
        (pathLast D _)).val := by
  simp [storedOrigin, not_lt_of_ge h]

theorem destination_origin (D : Digits) (F : Flows) (t : Address D F) :
    destination D F (origin D F t) = render D F t := by
  classical
  rcases t with z | ⟨k,x,i⟩
  · by_cases h : ∃ r, active D F r ∧ z.val ∈ path D r
    · obtain ⟨r,ha,hp⟩ := h
      let j : Fin (path D r).length := ⟨(path D r).idxOf z.val, List.idxOf_lt_length_iff.mpr hp⟩
      have hz : pathFree D r j = z := Subtype.ext (List.getElem_idxOf j.isLt)
      rw [← hz]
      simp only [origin, render]
      rw [freeOrigin_rail D F r ha]
      by_cases hj : 0 < j.val
      · rw [dite_eq_left hj]
        let a : Fin (path D r).length := ⟨j.val-1, (Nat.sub_le _ _).trans_lt j.isLt⟩
        have haa : a.val+1 = j.val := by dsimp [a]; omega
        have hbound : a.val+1 < (path D r).length := haa ▸ j.isLt
        have he := destination_path_step D F r ha a hbound
        have harg : (⟨a.val+1,hbound⟩ : Fin (path D r).length) = j := Fin.ext haa
        rw [harg] at he
        exact he
      · rw [dite_eq_right hj]
        have he : j = pathStart D r := Fin.ext (by change j.val = 0; omega)
        rw [he]
        exact destination_path_first D F r ha
    · simp only [origin, render]
      rw [freeOrigin_idle D F z h, destination_at_idle D F z.val z.property h]
  · simp only [origin, render]
    by_cases hi : i.val < remaining F k x
    · rw [storedOrigin_retained D F i hi]
      exact destination_retained D F k x i hi
    · cases k with
      | zero => exact (hi i.isLt).elim
      | succ k =>
        have hle := Nat.le_of_not_gt hi
        rw [storedOrigin_incoming D F i hle]
        have ht := i.isLt
        change i.val < remaining F (k+1) x + (incoming D F k x).length at ht
        have hh : i.val-remaining F (k+1) x < (incoming D F k x).length := by omega
        rw [destination_incoming D F k x _ hh, Nat.add_sub_of_le hle]

theorem incomingRail_of_key (D : Digits) (F : Flows) (r : Rail) (hr : active D F r)
    (h : (incoming D F r.1 r.2.1).idxOf (key r) < (incoming D F r.1 r.2.1).length :=
      List.idxOf_lt_length_iff.mpr (key_mem_incoming D F r hr)) :
    incomingRail D F r.1 r.2.1 ((incoming D F r.1 r.2.1).idxOf (key r)) h = r := by
  rcases r with ⟨k,x,a⟩
  unfold incomingRail
  rw [List.getElem_idxOf h]
  change (⟨k,x,laneOf ⟨a.childIndex,a.childIndex_lt⟩ a.index⟩ : Rail) = ⟨k,x,a⟩
  rw [lane_key_inverse]

theorem origin_surjective (D : Digits) (F : Flows) : Function.Surjective (origin D F) := by
  classical
  intro z
  by_cases hs : ∃ r : ReservoirLabel, site D r = z
  · obtain ⟨r, rfl⟩ := hs
    by_cases ha : active D F (outRail D r)
    · let q := outRail D r
      refine ⟨.inl (pathFree D q (pathStart D q)), ?_⟩
      simp only [origin]
      rw [freeOrigin_rail D F q ha]
      simp [pathStart, q, sourceLabel_outRail]
    · rcases r with ⟨k,x,i⟩
      have hn := Nat.le_of_not_gt (fun h => ha ((active_outRail D F ⟨k,x,i⟩).mpr h))
      have hbound : i.val-(F k x).val < remaining F k x := by
        change (F k x).val ≤ i.val at hn
        unfold remaining
        have hi := i.isLt
        omega
      let j : Fin (occupied D F k x) := ⟨_, hbound.trans_le (remaining_le_occupied D F k x)⟩
      refine ⟨.inr ⟨k,x,j⟩, ?_⟩
      simp only [origin]
      rw [storedOrigin_retained D F j hbound]
      have hej : (retainedLabel F k x j hbound).2.2 = i :=
        Fin.ext (Nat.add_sub_of_le hn)
      exact congrArg (fun q : Fin (capacity k) => site D ⟨k,x,q⟩) hej
  · by_cases hq : ∃ r, active D F r ∧ z ∈ path D r
    · obtain ⟨r,ha,hp⟩ := hq
      let j : Fin (path D r).length := ⟨(path D r).idxOf z, List.idxOf_lt_length_iff.mpr hp⟩
      have hz : (pathFree D r j).val = z := List.getElem_idxOf j.isLt
      by_cases hj : j.val+1 < (path D r).length
      · let i : Fin (path D r).length := ⟨j.val+1,hj⟩
        refine ⟨.inl (pathFree D r i), ?_⟩
        simp only [origin]
        rw [freeOrigin_rail D F r ha i, dite_eq_left (show 0 < i.val by dsimp [i]; omega)]
        exact hz
      · have he : j = pathLast D r := Fin.ext (by
          change j.val = (path D r).length-1
          have := j.isLt
          omega)
        rcases r with ⟨k,x,a⟩
        let r : Rail := ⟨k,x,a⟩
        let rank := (incoming D F k x).idxOf (key r)
        have hbound : rank < (incoming D F k x).length :=
          List.idxOf_lt_length_iff.mpr (key_mem_incoming D F r ha)
        let i : Fin (occupied D F (k+1) x) := ⟨remaining F (k+1) x+rank, by
          change remaining F (k+1) x+rank < remaining F (k+1) x +
            (incoming D F k x).length
          omega⟩
        refine ⟨.inr ⟨k+1,x,i⟩, ?_⟩
        simp only [origin]
        rw [storedOrigin_incoming D F i (show remaining F (k+1) x ≤ i.val by dsimp [i]; omega)]
        have hsub : i.val-remaining F (k+1) x = rank := by dsimp [i]; omega
        have hrr : incomingRail D F k x (i.val-remaining F (k+1) x)
            (by omega : i.val-remaining F (k+1) x < (incoming D F k x).length) = r := by
          have hfin : (⟨i.val-remaining F (k+1) x, by omega⟩ :
              Fin (incoming D F k x).length) = ⟨rank,hbound⟩ :=
            Fin.ext hsub
          exact (congrArg (fun t : Fin (incoming D F k x).length =>
            incomingRail D F k x t.val t.isLt) hfin).trans (incomingRail_of_key D F r ha hbound)
        rw [hrr]
        simpa only [he] using hz
    · exact ⟨.inl ⟨z,hs⟩, freeOrigin_idle D F ⟨z,hs⟩ hq⟩

def addressEquiv (D : Digits) (F : Flows) : Address D F ≃ Lattice :=
  Equiv.ofBijective (origin D F)
    ⟨fun a b h => render_injective D F ((destination_origin D F a).symm.trans
      ((congrArg (destination D F) h).trans (destination_origin D F b))),
      origin_surjective D F⟩

theorem destination_injective (D : Digits) (F : Flows) : Function.Injective (destination D F) := by
  have h (z : Lattice) : destination D F z = render D F ((addressEquiv D F).symm z) := by
    rw [← destination_origin]
    exact congrArg (destination D F) ((addressEquiv D F).apply_symm_apply z).symm
  exact fun a b he => (addressEquiv D F).symm.injective
    (render_injective D F ((h a).symm.trans (he.trans (h b))))

def cellPoints (D : Digits) (u : Plane) (k : ℕ) (x : Lattice) (n : ℕ) : Measure Plane :=
  Measure.sum fun i : Fin n => Measure.dirac (pointAt D k x i.val + u)

def configuration (D : Digits) (u : Plane) (n : ℕ → Lattice → ℕ) : Measure Plane :=
  (Measure.sum fun z : FreeSite D => Measure.dirac (latticePoint z.val + u)) +
    (Measure.sum fun p : ℕ × Lattice => cellPoints D u p.1 p.2 (n p.1 p.2))

theorem destination_measure (D : Digits) (F : Flows) (u : Plane) :
    (Measure.sum fun z => Measure.dirac (destination D F z + u)) =
      configuration D u (occupied D F) := by
  ext B hB
  simp only [Measure.sum_apply _ hB, configuration, Measure.add_apply, cellPoints]
  calc
    (∑' z : Lattice, Measure.dirac (destination D F z + u) B) =
        ∑' t : Address D F, Measure.dirac (render D F t + u) B := by
      rw [← (addressEquiv D F).tsum_eq]
      change (∑' t : Address D F, Measure.dirac (destination D F (origin D F t) + u) B) = _
      simp_rw [destination_origin]
    _ = _ := by
      let e := Equiv.sumEquivSigmaBool (FreeSite D) (OccupiedSlot D F)
      rw [← e.symm.tsum_eq, ENNReal.tsum_sigma', tsum_fintype, Fintype.sum_bool, add_comm]
      change (∑' z : FreeSite D, Measure.dirac (latticePoint z.val + u) B) +
        (∑' s : OccupiedSlot D F, Measure.dirac (pointAt D s.1 s.2.1 s.2.2.val + u) B) = _
      congr 1
      rw [ENNReal.tsum_sigma', ENNReal.tsum_prod']
      exact tsum_congr fun k => ENNReal.tsum_sigma' _

theorem cellPoints_succ (D : Digits) (u : Plane) (k : ℕ) (x : Lattice) (n : ℕ) :
    cellPoints D u k x (n+1) =
      cellPoints D u k x n + Measure.dirac (pointAt D k x n + u) := by
  ext B hB
  simp only [cellPoints, Measure.add_apply, Measure.sum_apply _ hB, tsum_fintype]
  rw [Fin.sum_univ_castSucc]
  rfl

theorem configuration_delete (D : Digits) (u : Plane) {n m : ℕ → Lattice → ℕ}
    (k : ℕ) (x : Lattice) (hx : n k x = m k x + 1)
    (hother : ∀ p : ℕ × Lattice, p ≠ (k,x) → n p.1 p.2 = m p.1 p.2) :
    configuration D u n = configuration D u m + Measure.dirac (pointAt D k x (m k x) + u) := by
  classical
  ext B hB
  simp only [configuration, Measure.add_apply, Measure.sum_apply _ hB]
  have hs₁ := ENNReal.tsum_eq_add_tsum_ite (f := fun p : ℕ × Lattice =>
    cellPoints D u p.1 p.2 (n p.1 p.2) B) (k,x)
  have hs₂ := ENNReal.tsum_eq_add_tsum_ite (f := fun p : ℕ × Lattice =>
    cellPoints D u p.1 p.2 (m p.1 p.2) B) (k,x)
  rw [hs₁, hs₂]
  have he : (∑' p : ℕ × Lattice, @ite ℝ≥0∞ (p = (k,x)) (Classical.propDecidable _) 0
        (cellPoints D u p.1 p.2 (n p.1 p.2) B)) =
      ∑' p : ℕ × Lattice, @ite ℝ≥0∞ (p = (k,x)) (Classical.propDecidable _) 0
        (cellPoints D u p.1 p.2 (m p.1 p.2) B) := by
    apply tsum_congr
    intro p
    by_cases hp : p = (k,x)
    · simp [hp]
    · simp [hp, hother p hp]
  rw [he, hx, cellPoints_succ, Measure.add_apply]
  ac_rfl

theorem floor_render_free (D : Digits) (F : Flows) (z : FreeSite D) :
    integerPart (render D F (.inl z)) = z.val := integerPart_latticePoint _

theorem floor_render_slot (D : Digits) (F : Flows) (k : ℕ) (x : Lattice)
    (i : Fin (occupied D F k x)) :
    integerPart (render D F (.inr ⟨k,x,i⟩)) = anchor D k x :=
  Slots.floor_of_mem (pointAt_in_cell D k x (i.isLt.trans_le (occupied_le_maxSlots D F k x)))

theorem floor_render_finite (D : Digits) (F : Flows) (z : Lattice) :
    ((fun t => integerPart (render D F t)) ⁻¹' {z}).Finite := by
  classical
  by_cases h : ∃ k x, anchor D k x = z
  · obtain ⟨k,x,hx⟩ := h
    let slots : Fin (occupied D F k x) → Address D F := fun i => .inr ⟨k,x,i⟩
    refine (Set.finite_range slots).subset ?_
    rintro (w | ⟨l,y,j⟩) hw
    · have he : w.val = z := (floor_render_free D F w).symm.trans hw
      exact (w.property ⟨⟨k,x,⟨0,capacity_pos k⟩⟩,hx.trans he.symm⟩).elim
    · have he : anchor D l y = anchor D k x :=
        (floor_render_slot D F l y j).symm.trans (hw.trans hx.symm)
      obtain ⟨rfl,rfl⟩ := anchor_eq_iff D he
      exact ⟨j,rfl⟩
  · let f (w : ↥(({z} : Set Lattice) ∩ {w | ¬ ∃ r, site D r = w})) : Address D F :=
      .inl ⟨w.val,w.property.2⟩
    have hf : (Set.range f).Finite := by
      have hfin : (({z} : Set Lattice) ∩ {w | ¬ ∃ r, site D r = w}).Finite :=
        (Set.finite_singleton z).subset Set.inter_subset_left
      haveI := hfin.fintype
      exact Set.finite_range f
    refine hf.subset ?_
    rintro (w | ⟨l,y,j⟩) hw
    · exact ⟨⟨w.val,(floor_render_free D F w).symm.trans hw,w.property⟩,rfl⟩
    · exact (h ⟨l,y,(floor_render_slot D F l y j).symm.trans hw⟩).elim

theorem floor_image_bounded_finite {B : Set Plane} (hB : Bornology.IsBounded B) :
    (integerPart '' B).Finite := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp hB
  refine ((Set.finite_Icc ⌊-R⌋ ⌊R⌋).prod (Set.finite_Icc ⌊-R⌋ ⌊R⌋)).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  have hh := hR hx
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
    Real.norm_eq_abs, max_le_iff] at hh
  exact ⟨⟨Int.floor_mono (abs_le.mp hh.1).1, Int.floor_mono (abs_le.mp hh.1).2⟩,
    ⟨Int.floor_mono (abs_le.mp hh.2).1, Int.floor_mono (abs_le.mp hh.2).2⟩⟩

theorem render_preimage_compact_finite (D : Digits) (F : Flows) (u : Plane)
    {K : Set Plane} (hK : IsCompact K) : ((fun t => render D F t + u) ⁻¹' K).Finite := by
  have hb : (integerPart '' ((fun x : Plane => x-u) '' K)).Finite :=
    floor_image_bounded_finite (hK.image (continuous_id.sub continuous_const)).isBounded
  refine (hb.preimage' (fun z _ => floor_render_finite D F z)).subset ?_
  intro t ht
  exact ⟨render D F t, ⟨render D F t+u, ht, add_sub_cancel_right _ _⟩, rfl⟩

theorem configuration_locallyFinite (D : Digits) (F : Flows) (u : Plane) :
    IsLocallyFiniteMeasure (configuration D u (occupied D F)) := by
  classical
  have h : configuration D u (occupied D F) =
      Measure.sum fun t : Address D F => Measure.dirac (render D F t + u) := by
    rw [← destination_measure, ← (show (Measure.sum fun z => Measure.dirac (destination D F z + u)) =
      Measure.sum fun t : Address D F => Measure.dirac (render D F t + u) from by
        ext B hB
        simp only [Measure.sum_apply _ hB]
        rw [← (addressEquiv D F).tsum_eq]
        change (∑' t : Address D F, Measure.dirac (destination D F (origin D F t)+u) B) = _
        simp_rw [destination_origin])]
  have : IsFiniteMeasureOnCompacts (configuration D u (occupied D F)) := by
    constructor
    intro K hK
    rw [h, Measure.sum_apply _ hK.isClosed.measurableSet]
    let L := (render_preimage_compact_finite D F u hK).toFinset
    rw [tsum_eq_sum (s := L)]
    · exact ENNReal.sum_lt_top.mpr (fun _ _ => measure_lt_top _ _)
    · intro t ht
      have hnot : render D F t + u ∉ K := by
        intro hm
        exact ht ((Set.Finite.mem_toFinset _).mpr hm)
      simp [Measure.dirac_apply' _ hK.isClosed.measurableSet, hnot]
  infer_instance

end Placement

namespace Trial

open Placement RandomOffsets

theorem position_sample (s : Source) (z : Lattice) :
    position (sample s) z =
      destination (digits s.2.1) (flowsOf s.2.2.2) (z-phaseAsLattice s.2.2.1) +
        (latticePoint (phaseAsLattice s.2.2.1)+s.1) := by
  apply Prod.ext <;>
    simp only [position, sample, displacement, latticePoint, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, Int.cast_sub] <;> ring

theorem pointMeasure_sample (s : Source) :
    pointMeasure (sample s) = configuration (digits s.2.1)
      (latticePoint (phaseAsLattice s.2.2.1)+s.1) (occupied (digits s.2.1) (flowsOf s.2.2.2)) := by
  rw [← destination_measure]
  ext B hB
  simp only [pointMeasure, Measure.sum_apply _ hB, position_sample, sub_eq_add_neg]
  exact (Equiv.addRight (-phaseAsLattice s.2.2.1)).tsum_eq
    (fun z => Measure.dirac (destination (digits s.2.1) (flowsOf s.2.2.2) z +
      (latticePoint (phaseAsLattice s.2.2.1)+s.1)) B)

theorem sample_simple_local (s : Source) :
    Function.Injective (position (sample s)) ∧ IsLocallyFiniteMeasure (pointMeasure (sample s)) := by
  constructor
  · intro a b h
    simp only [position_sample] at h
    exact sub_left_inj.mp (destination_injective _ _ (add_right_cancel h))
  · rw [pointMeasure_sample]
    exact configuration_locallyFinite _ _ _

end Trial

section MeasurableAssembly

variable {Ω C Z : Type} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace Z]

theorem measurable_branch [Countable C] [MeasurableSingletonClass C]
    (obs : Ω → C) (hobs : Measurable obs) (f : C → Ω → Z)
    (hf : ∀ c, Measurable (f c)) : Measurable (fun w => f (obs w) w) :=
  (measurable_from_prod_countable_right (f := fun p : C × Ω => f p.1 p.2) hf).comp
    (hobs.prodMk measurable_id)

theorem measurable_observation {Y : Type} [MeasurableSpace Y] [Nonempty Ω]
    [Countable C] [MeasurableSingletonClass C] (obs : Ω → C) (hobs : Measurable obs)
    (f : Ω → Y → Z) (hf : ∀ w, Measurable (f w))
    (hconst : ∀ w w', obs w = obs w' → ∀ y, f w y = f w' y) :
    Measurable (fun p : Ω × Y => f p.1 p.2) := by
  classical
  let rep (c : C) : Ω := if h : ∃ w, obs w = c then h.choose else Classical.choice inferInstance
  have hrep (w : Ω) : obs (rep (obs w)) = obs w := by
    let h : ∃ w', obs w' = obs w := ⟨w,rfl⟩
    simpa only [rep, dite_eq_left h] using h.choose_spec
  have hm := measurable_branch (obs ∘ Prod.fst) (hobs.comp measurable_fst)
      (fun c p => f (rep c) p.2) (fun c => (hf (rep c)).comp measurable_snd)
  have he : (fun p : Ω × Y => f (rep (obs p.1)) p.2) = (fun p => f p.1 p.2) :=
    funext fun p => hconst _ _ (hrep p.1) p.2
  exact he ▸ hm

/-- Assemble a measurable map from countable branches with unique labels. -/
theorem measurable_unique_cases {ι : Type} [Countable ι]
    (P : Ω → ι → Prop) (hP : ∀ i, MeasurableSet {w | P w i})
    (uniq : ∀ w i j, P w i → P w j → i = j)
    (g : ι → Ω → Z) (hg : ∀ i, Measurable (g i)) (fallback : Ω → Z)
    (hfall : Measurable fallback) :
    Measurable (fun w => open Classical in
      if h : ∃ i, P w i then g h.choose w else fallback w) := by
  classical
  intro B hB
  have hset :
      (fun w => if h : ∃ i, P w i then g h.choose w else fallback w) ⁻¹' B =
        (⋃ i, {w | P w i} ∩ (g i) ⁻¹' B) ∪
          ((⋃ i, {w | P w i})ᶜ ∩ fallback ⁻¹' B) := by
    ext w
    simp only [mem_preimage]
    by_cases hw : ∃ i, P w i
    · rw [dite_eq_left hw]
      simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff,
        mem_ofPred_eq, mem_compl_iff, hw, not_true_eq_false, false_and, or_false]
      exact ⟨fun h => ⟨hw.choose,hw.choose_spec,h⟩,
        fun ⟨i,hi,hm⟩ => (uniq w i hw.choose hi hw.choose_spec) ▸ hm⟩
    · rw [dite_eq_right hw]
      simp [show ∀ i, ¬ P w i from fun i hi => hw ⟨i,hi⟩]
  rw [hset]
  exact (MeasurableSet.iUnion (fun i => (hP i).inter ((hg i) hB))).union
    ((MeasurableSet.iUnion hP).compl.inter (hfall hB))

end MeasurableAssembly

namespace Trial

open Placement RandomOffsets Grid Routes

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : MeasurableSpace TwoAdic := borel TwoAdic

abbrev GridSeed := TwoAdic × TwoAdic
abbrev LocalGeometry := Lattice × Lattice × (Fin 4 × Fin 4)

def geometryAt (k : ℕ) (D : Digits) : LocalGeometry :=
  (offset D k, offset D (k+1), D.step k)

theorem measurable_geometryAt (k : ℕ) :
    Measurable fun w : GridSeed => geometryAt k (digits w) := by
  have hd : Measurable (fun w : TwoAdic => digit w k) := by
    let f (n : ℕ) : Fin 4 := ⟨(n / Geometry.side k) % 4, Nat.mod_lt _ (by decide)⟩
    have h : (fun w : TwoAdic => digit w k) = (fun w => f (squareResidue w (k+1))) := by
      funext w
      exact Fin.ext (Nat.mod_eq_of_lt (digit w k).isLt).symm
    rw [h]
    exact (measurable_of_countable f).comp (measurable_residue _)
  exact (measurable_offset k).prodMk
    ((measurable_offset (k+1)).prodMk ((hd.comp measurable_fst).prodMk (hd.comp measurable_snd)))

theorem geometryAt_agree {D E : Digits} {k : ℕ} (h : geometryAt k D = geometryAt k E) :
    offset D k = offset E k ∧ offset D (k+1) = offset E (k+1) ∧ D.step k = E.step k :=
  ⟨congrArg Prod.fst h, congrArg (fun v : LocalGeometry => v.2.1) h,
    congrArg (fun v : LocalGeometry => v.2.2) h⟩

theorem geometryAt_route {D E : Digits} (r : Rail)
    (h : geometryAt r.1 D = geometryAt r.1 E) : path D r = path E r := by
  obtain ⟨h₁,h₂,h₃⟩ := geometryAt_agree h
  simp [path, route, laneCol, laneRow, Routes.center, corner, sourceBlock, child, h₁, h₂, h₃]

theorem geometryAt_outRail {D E : Digits} (r : ReservoirLabel)
    (h : geometryAt r.1 D = geometryAt r.1 E) : outRail D r = outRail E r := by
  obtain ⟨_,_,h₃⟩ := geometryAt_agree h
  have hp : parent D r.1 r.2.1 = parent E r.1 r.2.1 := by simp [parent, h₃]
  have hc : ∀ j, child D r.1 (parent D r.1 r.2.1) j = child E r.1 (parent E r.1 r.2.1) j :=
    fun j => by simp [child, hp, h₃]
  have hi : childIndexOf D r.1 r.2.1 = childIndexOf E r.1 r.2.1 := by
    apply child_injective E r.1 (parent E r.1 r.2.1)
    rw [← hc _, child_childIndexOf, child_childIndexOf]
  simp [outRail, hp, hi]

theorem geometryAt_site {D E : Digits} (r : ReservoirLabel)
    (h : geometryAt r.1 D = geometryAt r.1 E) : site D r = site E r := by
  simp [site, reservoirCoord, Routes.center, corner, (geometryAt_agree h).1]

theorem geometryAt_active {D E : Digits} (F : Flows) (r : Rail)
    (h : geometryAt r.1 D = geometryAt r.1 E) : active D F r = active E F r := by
  simp [active, sourceBlock, child, (geometryAt_agree h).2.2]

theorem geometryAt_arrive {D E : Digits} (F : Flows) (r : Rail)
    (h : geometryAt r.1 D = geometryAt r.1 E) : arrive D F r = arrive E F r := by
  obtain ⟨_,h₂,h₃⟩ := geometryAt_agree h
  simp [arrive, pointAt, anchor, reservoirCoord, Routes.center, corner, incoming, child, h₂, h₃]

theorem geometryAt_leave {D E : Digits} (F : Flows) (r : ReservoirLabel)
    (h : geometryAt r.1 D = geometryAt r.1 E) : leave D F r = leave E F r := by
  have hp (i : ℕ) : pointAt D r.1 r.2.1 i = pointAt E r.1 r.2.1 i := by
    simp [pointAt, anchor, reservoirCoord, Routes.center, corner, (geometryAt_agree h).1]
  rw [leave, leave, ← geometryAt_outRail r h, ← geometryAt_site r h,
    geometryAt_route (outRail D r) h, hp]

theorem geometryAt_stepAlong {D E : Digits} (F : Flows) (r : Rail) (z : Lattice)
    (h : geometryAt r.1 D = geometryAt r.1 E) : stepAlong D F r z = stepAlong E F r z := by
  rw [stepAlong, stepAlong, geometryAt_route r h, geometryAt_arrive F r h]

abbrev GridFlow := GridSeed × EdgeField

theorem measurable_arrive_fixed (D : Digits) (r : Rail) :
    Measurable fun f : EdgeField => arrive D (flowsOf f) r := by
  rcases r with ⟨k,p,a⟩
  let C := Fin (Geometry.capacity (k+1)+1) × (Fin 16 → Fin (Geometry.capacity k+1))
  let obs : EdgeField → C := fun f =>
    (f (k+1,p), fun j : Fin 16 => f (k,child D k p j))
  have h₁ : Measurable (fun f : EdgeField => f (k+1,p)) := measurable_pi_apply _
  have h₂ : Measurable (fun (f : EdgeField) (j : Fin 16) => f (k,child D k p j)) :=
    Measurable.of_eval fun j => measurable_pi_apply (k,child D k p j)
  have hm : Measurable obs := h₁.prodMk h₂
  let g : C → Plane := fun v =>
    let I := (List.finRange 16).flatMap fun j =>
      ((List.finRange (Geometry.capacity k)).take (v.2 j).val).map ((j, ·))
    pointAt D (k+1) p (Geometry.capacity (k+1)-v.1.val+I.idxOf (key ⟨k,p,a⟩))
  change Measurable (g ∘ obs)
  exact (measurable_of_countable g).comp hm

theorem measurable_leave_fixed (D : Digits) (r : ReservoirLabel) :
    Measurable fun f : EdgeField => leave D (flowsOf f) r := by
  let g (v : Fin (Geometry.capacity r.1+1)) :=
    if r.2.2.val < v.val then latticePoint ((path D (outRail D r)).headD (site D r))
    else pointAt D r.1 r.2.1 (r.2.2.val-v.val)
  exact (measurable_of_countable g).comp (measurable_pi_apply (r.1,r.2.1))

theorem measurable_stepAlong_fixed (D : Digits) (r : Rail) (z : Lattice) :
    Measurable fun f : EdgeField => stepAlong D (flowsOf f) r z := by
  cases he : (path D r)[(path D r).idxOf z + 1]? with
  | none => simpa only [stepAlong, he] using measurable_arrive_fixed D r
  | some w => simpa only [stepAlong, he] using
      (measurable_const : Measurable (fun _ : EdgeField => latticePoint w))

theorem measurable_leave (r : ReservoirLabel) :
    Measurable fun p : GridFlow => leave (digits p.1) (flowsOf p.2) r :=
  measurable_observation (fun w => geometryAt r.1 (digits w)) (measurable_geometryAt _)
    (fun w f => leave (digits w) (flowsOf f) r) (fun w => measurable_leave_fixed (digits w) r)
    (fun _ _ h f => geometryAt_leave (flowsOf f) r h)

theorem measurable_stepAlong (r : Rail) (z : Lattice) :
    Measurable fun p : GridFlow => stepAlong (digits p.1) (flowsOf p.2) r z :=
  measurable_observation (fun w => geometryAt r.1 (digits w)) (measurable_geometryAt _)
    (fun w f => stepAlong (digits w) (flowsOf f) r z) (fun w => measurable_stepAlong_fixed (digits w) r z)
    (fun _ _ h f => geometryAt_stepAlong (flowsOf f) r z h)

theorem measurable_site (r : ReservoirLabel) :
    Measurable fun p : GridFlow => site (digits p.1) r :=
  measurable_observation (fun w => geometryAt r.1 (digits w)) (measurable_geometryAt _)
    (fun (w : GridSeed) (_ : EdgeField) => site (digits w) r) (fun _ => measurable_const)
    (fun _ _ h _ => geometryAt_site r h)

open Classical in
def activeAt (r : Rail) (z : Lattice) (p : GridFlow) : Bool :=
  if active (digits p.1) (flowsOf p.2) r ∧ z ∈ path (digits p.1) r then true else false

theorem measurable_activeAt (r : Rail) (z : Lattice) : Measurable (activeAt r z) := by
  classical
  apply measurable_observation (fun w => geometryAt r.1 (digits w)) (measurable_geometryAt _)
    (fun w f => activeAt r z (w,f))
  · intro w
    let D := digits w
    let g (a : Fin (Geometry.capacity r.1+1)) : Bool :=
      if r.2.2.index.val < a.val ∧ z ∈ path D r then true else false
    have he : Measurable (fun f : EdgeField => f (r.1,sourceBlock D r.2.1 r.2.2)) :=
      measurable_pi_apply _
    have hx : (fun f : EdgeField => activeAt r z (w,f)) =
        (fun f => g (f (r.1,sourceBlock D r.2.1 r.2.2))) := by
      funext f
      unfold activeAt g active flowsOf
      split_ifs <;> rfl
    exact hx.symm ▸ (measurable_of_countable g).comp he
  · intro w w' h f
    unfold activeAt
    rw [geometryAt_active (flowsOf f) r h, geometryAt_route r h]

private instance (k : ℕ) : Countable (Geometry.Lane k) := by
  refine Function.Injective.countable (f := fun a : Geometry.Lane k => (a.col,a.row,a.index)) ?_
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
  cases h
  rfl

theorem measurable_destination (z : Lattice) :
    Measurable fun p : GridFlow => destination (digits p.1) (flowsOf p.2) z := by
  classical
  have h₁ (r : ReservoirLabel) :
      MeasurableSet {p : GridFlow | site (digits p.1) r = z} :=
    measurable_site r (measurableSet_singleton z)
  have h₂ (r : Rail) :
      MeasurableSet {p : GridFlow | active (digits p.1) (flowsOf p.2) r ∧ z ∈ path (digits p.1) r} := by
    convert measurable_activeAt r z (measurableSet_singleton true) using 1
    ext p
    simp [activeAt]
  have hm := measurable_unique_cases
    (fun p : GridFlow => fun r : Rail => active (digits p.1) (flowsOf p.2) r ∧ z ∈ path (digits p.1) r)
    h₂ (fun p i j hi hj => route_address_unique (digits p.1) hi.2 hj.2)
    (fun r p => stepAlong (digits p.1) (flowsOf p.2) r z) (fun r => measurable_stepAlong r z)
    (fun _ => latticePoint z) measurable_const
  exact measurable_unique_cases (fun p : GridFlow => fun r : ReservoirLabel => site (digits p.1) r = z)
    h₁ (fun p i j hi hj => site_injective (digits p.1) (hi.trans hj.symm))
    (fun r p => leave (digits p.1) (flowsOf p.2) r) measurable_leave _ hm

theorem measurable_displacement_at (z : Lattice) : Measurable (fun g : Environment => displacement g z) := by
  let obs (g : Environment) := g.2.1
  have hm : Measurable obs := measurable_fst.comp measurable_snd
  exact measurable_branch obs hm (fun p g =>
    destination (digits g.1) (flowsOf g.2.2) (z-phaseAsLattice p)-latticePoint (z-phaseAsLattice p))
    (fun p => ((measurable_destination (z-phaseAsLattice p)).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).sub measurable_const)

theorem measurable_sample : Measurable sample :=
  measurable_fst.prodMk (Measurable.of_eval fun z => (measurable_displacement_at z).comp measurable_snd)

end Trial

namespace UnitShift

open Slots Trial

def oneCell : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico 0 1)

instance : IsProbabilityMeasure oneCell := by
  constructor
  rw [oneCell, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico]
  simp

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

theorem fract_add_preserving (t : ℝ) :
    MeasurePreserving (fun x : ℝ => Int.fract (x+t)) oneCell oneCell := by
  let q : ℝ → AddCircle (1 : ℝ) := fun x => x
  let e : AddCircle (1 : ℝ) → ℝ := fun a => (AddCircle.equivIco 1 0 a : ℝ)
  have hq : MeasurePreserving q oneCell (volume : Measure (AddCircle (1 : ℝ))) := by
    simpa [q, oneCell, restrict_Ico_eq_restrict_Ioc] using
      (AddCircle.measurePreserving_mk 1 0)
  have he : Measurable e :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  have heq : MeasurePreserving e (volume : Measure (AddCircle (1 : ℝ))) oneCell := by
    refine ⟨he, ?_⟩
    rw [← hq.map_eq, Measure.map_map he hq.measurable]
    have hmem : ∀ᵐ x ∂oneCell, x ∈ Set.Ico (0:ℝ) 1 :=
      ae_restrict_mem measurableSet_Ico
    have hcomp : e ∘ q =ᵐ[oneCell] id := by
      filter_upwards [hmem] with x hx
      have hx' : x ∈ Set.Ico (0:ℝ) (0+1) := by simpa using hx
      change ((AddCircle.equivIco 1 0) (x : AddCircle (1:ℝ)) : ℝ) = x
      rw [AddCircle.equivIco_coe_eq hx']
    rw [Measure.map_congr hcomp, Measure.map_id]
  have h := heq.comp ((measurePreserving_add_right (volume : Measure (AddCircle (1 : ℝ)))
    (q t)).comp hq)
  have heq' : (e ∘ (fun x : AddCircle (1:ℝ) => x + q t) ∘ q) =
      (fun x => Int.fract (x+t)) := by
    funext x
    change ((AddCircle.equivIco (1:ℝ) 0) ((x : AddCircle (1:ℝ)) + (t : AddCircle (1:ℝ))) : ℝ) = _
    rw [← AddCircle.coe_add]
    simpa using AddCircle.coe_equivIco_mk_apply (1:ℝ) (x+t)
  exact heq' ▸ h

def realResidue (t u : Plane) : Plane := u+t-latticePoint (integerPart (u+t))

theorem cellLaw_prod : cellLaw = oneCell.prod oneCell := by
  rw [cellLaw, oneCell, unitCell]
  exact (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) _ _).symm

theorem realResidue_preserving (t : Plane) : MeasurePreserving (realResidue t) cellLaw cellLaw := by
  rw [cellLaw_prod]
  exact (fract_add_preserving t.1).prod (fract_add_preserving t.2)

theorem cellAt_eq_preimage (z : Lattice) : cellAt z = integerPart ⁻¹' {z} := by
  ext x
  constructor
  · exact floor_of_mem
  · intro hx
    have hzx : integerPart x = z := hx
    exact ⟨Int.floor_eq_iff.mp (congrArg Prod.fst hzx),
      Int.floor_eq_iff.mp (congrArg Prod.snd hzx)⟩

theorem cellAt_cover : (⋃ z : Lattice, cellAt z) = Set.univ := by
  ext x
  simp [cellAt_eq_preimage]

theorem translated_cellLaw (z : Lattice) :
    cellLaw.map (fun x => latticePoint z+x) = (volume : Measure Plane).restrict (cellAt z) := by
  have hpres := measurePreserving_add_left (volume : Measure Plane) (latticePoint z)
  ext B hB
  rw [Measure.map_apply hpres.measurable hB, cellLaw, Measure.restrict_apply (hpres.measurable hB),
    Measure.restrict_apply hB]
  have hset : ((fun q => latticePoint z+q) ⁻¹' B) ∩ unitCell =
      (fun q => latticePoint z+q) ⁻¹' (B ∩ cellAt z) := by
    ext x
    simp only [mem_preimage, mem_inter_iff]
    apply and_congr_right
    intro _
    change ((0 : ℝ) ≤ x.1 ∧ x.1 < 1) ∧ ((0 : ℝ) ≤ x.2 ∧ x.2 < 1) ↔
      ((z.1 : ℝ) ≤ (z.1 : ℝ)+x.1 ∧ (z.1 : ℝ)+x.1 < (z.1 : ℝ)+1) ∧
      ((z.2 : ℝ) ≤ (z.2 : ℝ)+x.2 ∧ (z.2 : ℝ)+x.2 < (z.2 : ℝ)+1)
    constructor <;> rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hc : MeasurableSet (cellAt z) := measurableSet_Ico.prod measurableSet_Ico
  rw [hset, ← Measure.map_apply hpres.measurable (hB.inter hc), hpres.map_eq]

theorem cellLaw_sum :
    (Measure.sum fun z : Lattice => cellLaw.map (fun x => latticePoint z+x)) = volume := by
  simp_rw [translated_cellLaw]
  rw [← Measure.restrict_iUnion (s := cellAt) (fun _ _ h => cells_disjoint h)
    (fun _ => measurableSet_Ico.prod measurableSet_Ico), cellAt_cover, Measure.restrict_univ]

end UnitShift

namespace Grid

open PhysicsCommons.PC006508.Geometry

def axisScale (n : ℤ) (x : Lattice) : Lattice := (n*x.1,n*x.2)

theorem axisScale_add (n : ℤ) (x y : Lattice) :
    axisScale n (x+y) = axisScale n x + axisScale n y := by
  ext <;> simp [axisScale, mul_add]

theorem corner_injective (D : Digits) (k : ℕ) : Function.Injective (corner D k) := by
  intro p q h
  have hp : (side k : ℤ) ≠ 0 := by exact_mod_cast (side_pos k).ne'
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  exact Prod.ext (mul_left_cancel₀ hp (add_left_cancel hx)) (mul_left_cancel₀ hp (add_left_cancel hy))

structure Alignment (D E : Digits) (d : Lattice) where
  carry : ℕ → Lattice
  corner_eq : ∀ k p, corner E k (p+carry k) = corner D k p+d

theorem Alignment.child_eq {D E : Digits} {d : Lattice} (A : Alignment D E d)
    (k : ℕ) (p : Lattice) (j : Fin 16) :
    child E k (p+A.carry (k+1)) j = child D k p j+A.carry k := by
  apply corner_injective E k
  rw [corner_child, A.corner_eq, A.corner_eq, corner_child]
  ac_rfl

theorem Alignment.parent_eq {D E : Digits} {d : Lattice} (A : Alignment D E d)
    (k : ℕ) (p : Lattice) :
    parent E k (p+A.carry k) = parent D k p+A.carry (k+1) := by
  obtain ⟨j,hj⟩ := exists_child D k p
  conv_lhs => rw [← hj, ← A.child_eq, parent_child]

theorem Alignment.childIndex_eq {D E : Digits} {d : Lattice} (A : Alignment D E d)
    (k : ℕ) (p : Lattice) :
    Placement.childIndexOf E k (p+A.carry k) = Placement.childIndexOf D k p := by
  apply child_injective E k (parent E k (p+A.carry k))
  rw [Placement.child_childIndexOf, A.parent_eq, A.child_eq, Placement.child_childIndexOf]

end Grid

namespace Routes

open PhysicsCommons.PC006508.Geometry Grid

theorem walk_translate (a b d : ℤ) (i : ℕ) :
    walk (a+d) (b+d) i = walk a b i+d := by
  have h : a+d ≤ b+d ↔ a ≤ b := by omega
  simp only [walk, h]
  split_ifs <;> omega

theorem horizontalWalk_translate (a b y : ℤ) (d : Lattice) :
    horizontalWalk (a+d.1) (b+d.1) (y+d.2) =
      (horizontalWalk a b y).map (fun p => p+axisScale 2 d) := by
  have he : b+d.1-(a+d.1) = b-a := by ring
  rw [horizontalWalk, horizontalWalk, List.map_ofFn]
  simp only [he]
  congr 1
  funext i
  rw [walk_translate]
  apply Prod.ext <;> simp [horizontalSite, axisScale, mul_add]

theorem verticalWalk_translate (a b x : ℤ) (d : Lattice) :
    verticalWalk (a+d.2) (b+d.2) (x+d.1) =
      (verticalWalk a b x).map (fun p => p+axisScale 2 d) := by
  have he : b+d.2-(a+d.2) = b-a := by ring
  rw [verticalWalk, verticalWalk, List.map_ofFn]
  simp only [he]
  congr 1
  funext i
  rw [walk_translate]
  apply Prod.ext <;> simp [verticalSite, axisScale, mul_add] <;> ring

theorem center_translate {D E : Digits} {d : Lattice} (A : Alignment D E d)
    (k : ℕ) (p : Lattice) :
    center E k (p+A.carry k) = center D k p+d := by
  unfold center
  rw [A.corner_eq]
  ac_rfl

theorem route_translate {D E : Digits} {d : Lattice} (A : Alignment D E d)
    {k : ℕ} (p : Lattice) (a : Lane k) :
    route E (p+A.carry (k+1)) a = (route D p a).map (fun x => x+axisScale 2 d) := by
  have hs : sourceBlock E (p+A.carry (k+1)) a = sourceBlock D p a+A.carry k :=
    A.child_eq _ _ _
  have hh : laneRow E (p+A.carry (k+1)) a = laneRow D p a+d.2 := by
    simp [laneRow, A.corner_eq]
    ring
  have hv : laneCol E (p+A.carry (k+1)) a = laneCol D p a+d.1 := by
    simp [laneCol, A.corner_eq]
    ring
  rw [route, route, hs, center_translate A, center_translate A, hh, hv]
  simp only [Prod.fst_add, Prod.snd_add, horizontalWalk_translate, verticalWalk_translate,
    List.map_append]

theorem reservoir_translate {D E : Digits} {d : Lattice} (A : Alignment D E d)
    (k : ℕ) (p : Lattice) (i : Fin (capacity k)) :
    reservoirCoord E k (p+A.carry k) i = reservoirCoord D k p i+axisScale 2 d := by
  unfold reservoirCoord
  rw [center_translate A]
  apply Prod.ext <;> simp [reservoirSite, axisScale, mul_add] <;> ring

end Routes

namespace Trial

open RandomOffsets Grid

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : MeasurableSpace TwoAdic := borel TwoAdic

def seedLaw : Measure GridSeed := haar.prod haar

def addSeed (d : Lattice) (w : GridSeed) : GridSeed :=
  ((d.1 : TwoAdic)+w.1, (d.2 : TwoAdic)+w.2)

theorem addSeed_preserving (d : Lattice) : MeasurePreserving (addSeed d) seedLaw seedLaw :=
  (haar_add d.1).prod (haar_add d.2)

def gridCarry (d : Lattice) (w : GridSeed) (k : ℕ) : Lattice :=
  ((d.1 + (offset (digits w) k).1) / Geometry.side k,
    (d.2 + (offset (digits w) k).2) / Geometry.side k)

def addSeed_alignment (d : Lattice) (w : GridSeed) :
    Alignment (digits w) (digits (addSeed d w)) d where
  carry := gridCarry d w
  corner_eq k p := by
    have h₁ := residue_add (2*k+10) d.1 w.1
    have h₂ := residue_add (2*k+10) d.2 w.2
    have hh : ((2^(2*k+10) : ℕ) : ℤ) = Geometry.side k := by rw [Geometry.side_multiple]
    rw [hh] at h₁ h₂
    apply Prod.ext
    · simp only [corner, gridCarry, offset_digits, addSeed, Prod.fst_add]
      change (residue (2*k+10) ((d.1 : TwoAdic)+w.1) : ℤ) +
        (Geometry.side k : ℤ) * (p.1 + (d.1 + residue (2*k+10) w.1) / Geometry.side k) = _
      rw [h₁, mul_add, add_left_comm, Int.emod_add_mul_ediv]
      unfold squareResidue
      ring
    · simp only [corner, gridCarry, offset_digits, addSeed, Prod.snd_add]
      change (residue (2*k+10) ((d.2 : TwoAdic)+w.2) : ℤ) +
        (Geometry.side k : ℤ) * (p.2 + (d.2 + residue (2*k+10) w.2) / Geometry.side k) = _
      rw [h₂, mul_add, add_left_comm, Int.emod_add_mul_ediv]
      unfold squareResidue
      ring

def phaseShift (z : Lattice) (p : ShiftPhase) : ShiftPhase :=
  (⟨((z.1 + p.1.val) % 2).toNat, by omega⟩,
    ⟨((z.2 + p.2.val) % 2).toNat, by omega⟩)

def phaseCarry (z : Lattice) (p : ShiftPhase) : Lattice :=
  ((z.1 + p.1.val)/2,(z.2 + p.2.val)/2)

theorem phaseCarry_eq (z : Lattice) (p : ShiftPhase) :
    phaseAsLattice (phaseShift z p) + axisScale 2 (phaseCarry z p) =
      z + phaseAsLattice p := by
  apply Prod.ext <;>
    simp only [phaseAsLattice, phaseShift, axisScale, phaseCarry, Prod.fst_add, Prod.snd_add] <;> omega

theorem phaseShift_neg (z : Lattice) (p : ShiftPhase) :
    phaseShift (-z) (phaseShift z p) = p := by
  have h₁ := p.1.isLt
  have h₂ := p.2.isLt
  apply Prod.ext <;> apply Fin.ext <;>
    simp only [phaseShift, Prod.fst_neg, Prod.snd_neg] <;> omega

def phaseEquiv (z : Lattice) : Equiv.Perm ShiftPhase where
  toFun := phaseShift z
  invFun := phaseShift (-z)
  left_inv := phaseShift_neg z
  right_inv p := by simpa only [neg_neg] using phaseShift_neg (-z) p

theorem phaseShift_preserving (z : Lattice) : MeasurePreserving (phaseShift z) phaseLaw phaseLaw := by
  let C : Unit → Type := fun _ => ShiftPhase
  exact ⟨measurable_of_countable _, FiniteProduct.uniform_perm (A := C) () (phaseEquiv z)⟩

end Trial

namespace Placement

open Grid Routes PhysicsCommons.PC006508.Geometry

theorem latticePoint_add (a b : Lattice) :
    latticePoint (a+b) = latticePoint a+latticePoint b := by
  apply Prod.ext <;> simp [latticePoint, Int.cast_add]

def labelShift (q : ℕ → Lattice) (r : ReservoirLabel) : ReservoirLabel :=
  ⟨r.1,r.2.1+q r.1,r.2.2⟩

def railShift (q : ℕ → Lattice) (r : Rail) : Rail :=
  ⟨r.1,r.2.1+q (r.1+1),r.2.2⟩

def flowShift (q : ℕ → Lattice) (F : Flows) : Flows :=
  fun k x => F k (x-q k)

theorem labelShift_surjective (q : ℕ → Lattice) : Function.Surjective (labelShift q) := by
  rintro ⟨k,x,i⟩
  exact ⟨⟨k,x-q k,i⟩, by simp [labelShift]⟩

theorem railShift_surjective (q : ℕ → Lattice) : Function.Surjective (railShift q) := by
  rintro ⟨k,x,a⟩
  exact ⟨⟨k,x-q (k+1),a⟩, by simp [railShift]⟩

theorem site_translate {D E : Digits} {d : Lattice} (A : Alignment D E d)
    (r : ReservoirLabel) :
    site E (labelShift A.carry r) = site D r+axisScale 2 d :=
  reservoir_translate A _ _ _

theorem path_translate {D E : Digits} {d : Lattice} (A : Alignment D E d) (r : Rail) :
    path E (railShift A.carry r) = (path D r).map (fun x => x+axisScale 2 d) :=
  route_translate A _ _

theorem active_translate {D E : Digits} {d : Lattice} (A : Alignment D E d)
    (F : Flows) (r : Rail) :
    active E (flowShift A.carry F) (railShift A.carry r) ↔ active D F r := by
  change r.2.2.index.val < (F r.1
      (sourceBlock E (r.2.1+A.carry (r.1+1)) r.2.2-A.carry r.1)).val ↔ _
  unfold sourceBlock
  rw [A.child_eq, add_sub_cancel_right]
  rfl

theorem outRail_translate {D E : Digits} {d : Lattice} (A : Alignment D E d)
    (r : ReservoirLabel) :
    outRail E (labelShift A.carry r) = railShift A.carry (outRail D r) := by
  rcases r with ⟨k,x,i⟩
  change (⟨k,parent E k (x+A.carry k),laneOf (childIndexOf E k (x+A.carry k)) i⟩ : Rail) =
    ⟨k,parent D k x+A.carry (k+1),laneOf (childIndexOf D k x) i⟩
  rw [A.parent_eq, A.childIndex_eq]

theorem pointAt_translate {D E : Digits} {d : Lattice} (A : Alignment D E d)
    (k : ℕ) (x : Lattice) (i : ℕ) :
    pointAt E k (x+A.carry k) i = pointAt D k x i+latticePoint (axisScale 2 d) := by
  unfold pointAt anchor
  rw [reservoir_translate A]
  apply Prod.ext <;> simp [latticePoint, Int.cast_add] <;> ring

theorem incoming_translate {D E : Digits} {d : Lattice} (A : Alignment D E d)
    (F : Flows) (k : ℕ) (x : Lattice) :
    incoming E (flowShift A.carry F) k (x+A.carry (k+1)) = incoming D F k x := by
  unfold incoming flowShift
  simp only [A.child_eq, add_sub_cancel_right]

theorem arrive_translate {D E : Digits} {d : Lattice} (A : Alignment D E d)
    (F : Flows) (r : Rail) :
    arrive E (flowShift A.carry F) (railShift A.carry r) =
      arrive D F r+latticePoint (axisScale 2 d) := by
  rcases r with ⟨k,p,a⟩
  simp [arrive, railShift, flowShift, incoming_translate A, pointAt_translate A, key] <;> rfl

private theorem headD_add (L : List Lattice) (a z : Lattice) :
    (L.map fun x => x+a).headD (z+a) = L.headD z+a := by cases L <;> rfl

theorem leave_translate {D E : Digits} {d : Lattice} (A : Alignment D E d)
    (F : Flows) (r : ReservoirLabel) :
    leave E (flowShift A.carry F) (labelShift A.carry r) =
      leave D F r+latticePoint (axisScale 2 d) := by
  rw [leave, leave, outRail_translate A, path_translate A, site_translate A, headD_add,
    latticePoint_add]
  simp [labelShift, flowShift, pointAt_translate A, ite_add]

private theorem idxOf_add_of_mem (L : List Lattice) (hL : L.Nodup) (a z : Lattice)
    (hz : z ∈ L) : (L.map fun x => x+a).idxOf (z+a) = L.idxOf z := by
  have hi := List.idxOf_lt_length_iff.mpr hz
  have hi' : L.idxOf z < (L.map fun x => x+a).length := by simpa using hi
  have hp := (hL.map (fun _ _ h => add_right_cancel h)).idxOf_getElem (L.idxOf z) hi'
  simpa only [List.getElem_map, List.getElem_idxOf hi] using hp

theorem stepAlong_translate {D E : Digits} {d : Lattice} (A : Alignment D E d)
    (F : Flows) (r : Rail) (z : Lattice) (hz : z ∈ path D r) :
    stepAlong E (flowShift A.carry F) (railShift A.carry r) (z+axisScale 2 d) =
      stepAlong D F r z+latticePoint (axisScale 2 d) := by
  rw [stepAlong, stepAlong, path_translate A, idxOf_add_of_mem _ (path_nodup D r) _ _ hz,
    List.getElem?_map, arrive_translate A]
  cases (path D r)[(path D r).idxOf z+1]? <;> simp [latticePoint_add]

theorem destination_translate {D E : Digits} {d : Lattice} (A : Alignment D E d)
    (F : Flows) (z : Lattice) :
    destination E (flowShift A.carry F) (z+axisScale 2 d) =
      destination D F z+latticePoint (axisScale 2 d) := by
  classical
  by_cases hs : ∃ r : ReservoirLabel, site D r = z
  · obtain ⟨r,rfl⟩ := hs
    rw [← site_translate A, destination_at_site, destination_at_site, leave_translate A]
  · by_cases hr : ∃ r, active D F r ∧ z ∈ path D r
    · obtain ⟨r,ha,hz⟩ := hr
      have ha' := (active_translate A F r).mpr ha
      have hz' : z+axisScale 2 d ∈ path E (railShift A.carry r) := by
        rw [path_translate A]
        exact List.mem_map.mpr ⟨z,hz,rfl⟩
      rw [destination_at_active_path E _ _ _ ha' hz', destination_at_active_path D _ _ _ ha hz,
        stepAlong_translate A F r z hz]
    · have hs' : ¬ ∃ r : ReservoirLabel, site E r = z+axisScale 2 d := by
        rintro ⟨r,he⟩
        obtain ⟨q,rfl⟩ := labelShift_surjective A.carry r
        rw [site_translate A] at he
        exact hs ⟨q,add_right_cancel he⟩
      have hr' : ¬ ∃ r, active E (flowShift A.carry F) r ∧ z+axisScale 2 d ∈ path E r := by
        rintro ⟨r,ha,hz⟩
        obtain ⟨q,rfl⟩ := railShift_surjective A.carry r
        rw [path_translate A] at hz
        obtain ⟨w,hw,he⟩ := List.mem_map.mp hz
        have hwz : w = z := add_right_cancel he
        exact hr ⟨q,(active_translate A F q).mp ha,hwz ▸ hw⟩
      rw [destination_at_idle E _ _ hs' hr', destination_at_idle D F z hs hr, latticePoint_add]

end Placement

namespace Trial

open Placement Grid RandomOffsets

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : MeasurableSpace TwoAdic := borel TwoAdic

abbrev edgeIndexShift (q : ℕ → Lattice) : Edge ≃ Edge where
  toFun e := (e.1,e.2+q e.1)
  invFun e := (e.1,e.2-q e.1)
  left_inv e := by simp
  right_inv e := by simp

def shiftEdges (q : ℕ → Lattice) (f : EdgeField) : EdgeField :=
  fun e => f (e.1,e.2-q e.1)

theorem shiftEdges_preserving (q : ℕ → Lattice) :
    MeasurePreserving (shiftEdges q) edgeLaw edgeLaw := by
  refine ⟨Measurable.of_eval fun e => measurable_pi_apply (e.1,e.2-q e.1), ?_⟩
  unfold edgeLaw FiniteProduct.law
  have h := Measure.infinitePi_map_piCongrLeft (FiniteProduct.uniform (A := EdgeValue))
    (edgeIndexShift q)
  change Measure.map (MeasurableEquiv.piCongrLeft EdgeValue (edgeIndexShift q))
    (Measure.infinitePi (FiniteProduct.uniform (A := EdgeValue))) = _ at h
  have he : shiftEdges q =
      (MeasurableEquiv.piCongrLeft EdgeValue (edgeIndexShift q) : EdgeField → EdgeField) := by
    funext F e
    obtain ⟨i,rfl⟩ := (edgeIndexShift q).surjective e
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rcases i with ⟨k,x⟩
    change F (k,x+q k-q k) = F (k,x)
    rw [add_sub_cancel_right]
  rw [he]
  exact h

theorem measurable_addSeed_carry (z : Lattice) :
    Measurable fun p : ShiftPhase × GridSeed => addSeed (phaseCarry z p.1) p.2 :=
  measurable_branch Prod.fst measurable_fst (fun a p => addSeed (phaseCarry z a) p.2)
    (fun a => (addSeed_preserving (phaseCarry z a)).measurable.comp measurable_snd)

theorem measurable_gridCarry (k : ℕ) (z : Lattice) :
    Measurable fun p : GridSeed × ShiftPhase => gridCarry (phaseCarry z p.2) p.1 k := by
  let f (a : ShiftPhase) (w : Lattice) :=
    (((phaseCarry z a).1+w.1) / (Geometry.side k : ℤ),
      ((phaseCarry z a).2+w.2) / (Geometry.side k : ℤ))
  exact measurable_branch Prod.snd measurable_snd
    (fun a p => f a (offset (digits p.1) k))
    (fun a => (measurable_of_countable (f a)).comp ((measurable_offset k).comp measurable_fst))

def reindexEnvironment (z : Lattice) (s : Environment) : Environment :=
  let d := phaseCarry z s.2.1
  (addSeed d s.1, phaseShift z s.2.1, shiftEdges (gridCarry d s.1) s.2.2)

theorem displacement_reindex (z : Lattice) (g : Environment) (a : Lattice) :
    displacement (reindexEnvironment z g) (a+z) = displacement g a := by
  rcases g with ⟨w,p,F⟩
  let d := phaseCarry z p
  let A := addSeed_alignment d w
  have harg : a+z-phaseAsLattice (phaseShift z p) =
      (a-phaseAsLattice p)+axisScale 2 d := by
    have he := phaseCarry_eq z p
    apply Prod.ext
    · have hx := congrArg Prod.fst he
      simp only [Prod.fst_add, Prod.fst_sub, d] at hx ⊢
      omega
    · have hy := congrArg Prod.snd he
      simp only [Prod.snd_add, Prod.snd_sub, d] at hy ⊢
      omega
  change destination (digits (addSeed d w)) (flowShift A.carry (flowsOf F))
      (a+z-phaseAsLattice (phaseShift z p)) -
      latticePoint (a+z-phaseAsLattice (phaseShift z p)) =
    destination (digits w) (flowsOf F) (a-phaseAsLattice p) -
      latticePoint (a-phaseAsLattice p)
  rw [harg, destination_translate A, latticePoint_add, add_sub_add_right_eq_sub]

instance : IsProbabilityMeasure phaseLaw :=
  inferInstanceAs (IsProbabilityMeasure (FiniteProduct.uniform (A := fun _ : Unit => ShiftPhase) ()))

instance : IsProbabilityMeasure seedLaw := by
  unfold seedLaw
  infer_instance

instance : IsProbabilityMeasure environmentLaw := by
  change IsProbabilityMeasure (seedLaw.prod (phaseLaw.prod edgeLaw))
  infer_instance

instance : IsProbabilityMeasure sourceLaw := by
  unfold sourceLaw
  infer_instance

theorem shiftEdges_joint_measurable (z : Lattice) : Measurable
    (fun p : (GridSeed × ShiftPhase) × EdgeField =>
      shiftEdges (gridCarry (phaseCarry z p.1.2) p.1.1) p.2) := by
  apply Measurable.of_eval
  intro e
  exact measurable_branch (Z := EdgeValue e)
    (fun p : (GridSeed × ShiftPhase) × EdgeField => gridCarry (phaseCarry z p.1.2) p.1.1 e.1)
    ((measurable_gridCarry e.1 z).comp measurable_fst)
    (fun q p => (p.2 (e.1,e.2-q) : EdgeValue e))
    (fun q => (measurable_pi_apply (X := EdgeValue) (e.1,e.2-q)).comp measurable_snd)

theorem reindexEnvironment_preserving (z : Lattice) :
    MeasurePreserving (reindexEnvironment z) environmentLaw environmentLaw := by
  have hbase' := (phaseShift_preserving z).skew_product
    (g := fun (p : ShiftPhase) w => addSeed (phaseCarry z p) w)
    (measurable_addSeed_carry z)
    (Filter.Eventually.of_forall fun p => (addSeed_preserving (phaseCarry z p)).map_eq)
  have hbase : MeasurePreserving
      (fun p : GridSeed × ShiftPhase => (addSeed (phaseCarry z p.2) p.1, phaseShift z p.2))
      (seedLaw.prod phaseLaw) (seedLaw.prod phaseLaw) :=
    Measure.measurePreserving_swap.comp (hbase'.comp Measure.measurePreserving_swap)
  have hskew := hbase.skew_product
    (g := fun p F => shiftEdges (gridCarry (phaseCarry z p.2) p.1) F)
    (shiftEdges_joint_measurable z)
    (Filter.Eventually.of_forall fun p =>
      (shiftEdges_preserving (gridCarry (phaseCarry z p.2) p.1)).map_eq)
  let T := measurePreserving_prodAssoc seedLaw phaseLaw edgeLaw
  exact T.comp (hskew.comp (MeasurePreserving.symm MeasurableEquiv.prodAssoc T))

theorem measurable_integerPart : Measurable integerPart :=
  (Int.measurable_floor.comp measurable_fst).prodMk (Int.measurable_floor.comp measurable_snd)

def reindexSource (t : Plane) (s : Source) : Source :=
  (UnitShift.realResidue t s.1, reindexEnvironment (integerPart (s.1+t)) s.2)

theorem reindexSource_preserving (t : Plane) :
    MeasurePreserving (reindexSource t) sourceLaw sourceLaw :=
  (UnitShift.realResidue_preserving t).skew_product
    (g := fun u => reindexEnvironment (integerPart (u+t)))
    (measurable_branch (fun s : Source => integerPart (s.1+t))
      (measurable_integerPart.comp (measurable_fst.add measurable_const))
      (fun z s => reindexEnvironment z s.2)
      (fun z => (reindexEnvironment_preserving z).measurable.comp measurable_snd))
    (Filter.Eventually.of_forall fun u => (reindexEnvironment_preserving (integerPart (u+t))).map_eq)

theorem sample_reindex (t : Plane) (s : Source) :
    sample (reindexSource t s) = translateMatching t (sample s) := by
  let z := integerPart (s.1+t)
  change (UnitShift.realResidue t s.1, displacement (reindexEnvironment z s.2)) =
    (UnitShift.realResidue t s.1, fun a => displacement s.2 (a-z))
  rw [Prod.mk.injEq]
  refine ⟨rfl,?_⟩
  funext a
  change displacement (reindexEnvironment z s.2) a = displacement s.2 (a-z)
  have h := displacement_reindex z s.2 (a-z)
  rw [sub_add_cancel] at h
  exact h

theorem matchingLaw_probability : IsProbabilityMeasure matchingLaw :=
  (Measure.isProbabilityMeasure_map_iff measurable_sample.aemeasurable).mpr inferInstance

theorem matchingLaw_uniform_shift : Measure.map Prod.fst matchingLaw = cellLaw := by
  rw [matchingLaw, Measure.map_map measurable_fst measurable_sample]
  exact (measurePreserving_fst (μ := cellLaw) (ν := environmentLaw)).map_eq

theorem matchingLaw_stationary (t : Plane) :
    MeasurePreserving (translateMatching t) matchingLaw matchingLaw := by
  refine ⟨measurable_translateMatching t, ?_⟩
  unfold matchingLaw
  rw [Measure.map_map (measurable_translateMatching t) measurable_sample]
  have he : translateMatching t ∘ sample = sample ∘ reindexSource t :=
    funext fun s => (sample_reindex t s).symm
  rw [he, ← Measure.map_map measurable_sample (reindexSource_preserving t).measurable,
    (reindexSource_preserving t).map_eq]

theorem matchingLaw_simple_local : ∀ᵐ a ∂matchingLaw,
    Function.Injective (position a) ∧ IsLocallyFiniteMeasure (pointMeasure a) := by
  let K : ℕ → Set Plane := fun n => Metric.closedBall 0 n
  have hK (n : ℕ) : IsCompact (K n) := isCompact_closedBall _ _
  have hloc (a : MatchingSample) (h : ∀ n, pointMeasure a (K n) < ∞) :
      IsLocallyFiniteMeasure (pointMeasure a) := by
    have : IsFiniteMeasureOnCompacts (pointMeasure a) := by
      constructor
      intro C hC
      obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp hC.isBounded
      obtain ⟨n,hn⟩ := exists_nat_ge R
      exact (measure_mono (hR.trans (Metric.closedBall_subset_closedBall hn))).trans_lt (h n)
    infer_instance
  have himp : MeasurableSet {a : MatchingSample | ∀ b c, position a b = position a c → b = c} := by
    rw [show {a : MatchingSample | ∀ b c, position a b = position a c → b = c} =
        ⋂ b : Lattice, ⋂ c : Lattice, {a | position a b = position a c → b = c} by
      ext a
      simp]
    apply MeasurableSet.iInter
    intro b
    apply MeasurableSet.iInter
    intro c
    by_cases h : b = c
    · simp [h]
    · simpa only [h, imp_false, Set.compl_setOf] using
        (measurableSet_eq_fun (measurable_position b) (measurable_position c)).compl
  have hfin : MeasurableSet {a : MatchingSample | ∀ n, pointMeasure a (K n) < ∞} := by
    rw [show {a : MatchingSample | ∀ n, pointMeasure a (K n) < ∞} =
        ⋂ n : ℕ, {a | pointMeasure a (K n) < ∞} by ext a; simp]
    apply MeasurableSet.iInter
    intro n
    exact measurableSet_lt ((Measure.measurable_coe (hK n).isClosed.measurableSet).comp
      measurable_pointMeasure) measurable_const
  have hmeas : MeasurableSet {a : MatchingSample | Function.Injective (position a) ∧
      ∀ n, pointMeasure a (K n) < ∞} := himp.inter hfin
  have hev := (ae_map_iff (μ := sourceLaw) measurable_sample.aemeasurable hmeas).mpr
    (Filter.Eventually.of_forall fun s => by
      obtain ⟨hi,hl⟩ := sample_simple_local s
      letI := hl
      exact ⟨hi,fun n => (hK n).measure_lt_top⟩)
  filter_upwards [hev] with a ha
  exact ⟨ha.1,hloc a ha.2⟩

private def intensityTerm (B : Set Plane) (z : Lattice) (u : Plane) (v : Plane) : ℝ≥0∞ :=
  B.indicator 1 (latticePoint z+u+v)

private theorem measurable_intensityTerm {Ω : Type} [MeasurableSpace Ω] {B : Set Plane}
    (hB : MeasurableSet B) (z : Lattice) {u v : Ω → Plane}
    (hu : Measurable u) (hv : Measurable v) :
    Measurable fun s => intensityTerm B z (u s) (v s) :=
  (measurable_one.indicator hB).comp ((measurable_const.add hu).add hv)

private theorem intensityTerm_lintegral (B : Set Plane) (hB : MeasurableSet B) (z : Lattice)
    (v : Plane) :
    (∫⁻ u, intensityTerm B z u v ∂cellLaw) =
      ((cellLaw.map (fun u => latticePoint z+u)).map (fun x => x+v)) B := by
  have h₁ : Measurable (fun u : Plane => latticePoint z+u) := measurable_const.add measurable_id
  have h₂ : Measurable (fun u : Plane => u+v) := measurable_id.add measurable_const
  rw [Measure.map_map h₂ h₁, Measure.map_apply (h₂.comp h₁) hB]
  rw [← lintegral_indicator_one (hB.preimage (h₂.comp h₁))]
  apply lintegral_congr
  intro u
  rfl

private theorem intensityTerm_tsum (B : Set Plane) (hB : MeasurableSet B) (v : Plane) :
    (∑' z : Lattice, ∫⁻ u, intensityTerm B z u v ∂cellLaw) = volume B := by
  simp_rw [intensityTerm_lintegral B hB]
  have ht := measurePreserving_add_right (volume : Measure Plane) v
  rw [← Measure.sum_apply _ hB, ← Measure.map_sum ht.measurable.aemeasurable,
    UnitShift.cellLaw_sum, ht.map_eq]

theorem matchingLaw_unit_intensity (B : Set Plane) (hB : MeasurableSet B) :
    (∫⁻ a, pointMeasure a B ∂matchingLaw) = volume B := by
  let A (z : Lattice) (s : Source) := intensityTerm B z s.1 (displacement s.2 z)
  have hA (z : Lattice) : Measurable (A z) :=
    measurable_intensityTerm hB z measurable_fst ((measurable_displacement_at z).comp measurable_snd)
  have hpoint (s : Source) : pointMeasure (sample s) B = ∑' z, A z s := by
    rw [pointMeasure, Measure.sum_apply _ hB]
    apply tsum_congr
    intro z
    simp [Measure.dirac_apply' _ hB, A, intensityTerm, position, sample]
  have hterm (z : Lattice) : (∫⁻ s, A z s ∂sourceLaw) =
      ∫⁻ g, ∫⁻ u, intensityTerm B z u (displacement g 0) ∂cellLaw ∂environmentLaw := by
    have hm : Measurable (fun g : Environment => ∫⁻ u, A z (u,g) ∂cellLaw) :=
      (hA z).lintegral_prod_left
    rw [sourceLaw, lintegral_prod_symm' _ (hA z)]
    conv_lhs => rw [← (reindexEnvironment_preserving z).lintegral_comp hm]
    apply lintegral_congr
    intro g
    have hd := displacement_reindex z g 0
    rw [zero_add] at hd
    simp only [A, hd]
  have hm : Measurable (fun a : MatchingSample => pointMeasure a B) :=
    (Measure.measurable_coe hB).comp measurable_pointMeasure
  rw [matchingLaw, lintegral_map hm measurable_sample]
  simp_rw [hpoint]
  rw [lintegral_tsum (fun z => (hA z).aemeasurable)]
  simp_rw [hterm]
  rw [← lintegral_tsum]
  · simp only [intensityTerm_tsum B hB, lintegral_const, measure_univ, mul_one]
  · intro z
    exact (measurable_intensityTerm hB z (Ω := Source) measurable_fst
      ((measurable_displacement_at 0).comp measurable_snd)).lintegral_prod_left.aemeasurable

theorem measurable_chainBlock (k : ℕ) : Measurable fun w : GridSeed => chainBlock (digits w) k := by
  induction k with
  | zero =>
    exact (measurable_of_countable
      (fun a : Lattice => (-a.1 / (Geometry.side 0 : ℤ), -a.2 / (Geometry.side 0 : ℤ)))).comp
      (measurable_offset 0)
  | succ k ih =>
    let next (h : LocalGeometry × Lattice) : Lattice :=
      ((h.2.1 - h.1.2.2.1.val) / 4, (h.2.2 - h.1.2.2.2.val) / 4)
    exact (measurable_of_countable next).comp ((measurable_geometryAt k).prodMk ih)

theorem measurable_rotate (e : Edge) :
    Measurable fun p : GridFlow => rotate (digits p.1) p.2 e := by
  let f (b : Lattice) (p : GridFlow) : EdgeValue e :=
    (if e.2 = b then finRotate (Geometry.capacity e.1 + 1) else Equiv.refl _) (p.2 e)
  exact measurable_branch (fun p : GridFlow => chainBlock (digits p.1) e.1)
    ((measurable_chainBlock e.1).comp measurable_fst) f
    (fun b => (measurable_of_countable (fun v : EdgeValue e =>
      (if e.2 = b then finRotate (Geometry.capacity e.1 + 1) else Equiv.refl _) v)).comp
        ((measurable_pi_apply e).comp measurable_snd))

def rotatePair (w : GridSeed) (p : ShiftPhase × EdgeField) : ShiftPhase × EdgeField :=
  (p.1,rotate (digits w) p.2)

def rotateEnvironment (g : Environment) : Environment :=
  (g.1,rotatePair g.1 g.2)

private theorem rotateCoordinate_measurable (e : Edge) :
    Measurable (fun p : Environment => rotate (digits p.1) p.2.2 e) := by
  have hval : Measurable (fun p : Environment => p.2.2 e) :=
    (measurable_pi_apply (X := EdgeValue) e).comp (measurable_snd.comp measurable_snd)
  have hrotate : Measurable (fun v : EdgeValue e => finRotate (Geometry.capacity e.1+1) v) :=
    measurable_of_countable _
  have hobs : Measurable (fun p : Environment => chainBlock (digits p.1) e.1) :=
    (measurable_chainBlock e.1).comp measurable_fst
  have hset : MeasurableSet {p : Environment | e.2 = chainBlock (digits p.1) e.1} :=
    measurableSet_eq_fun measurable_const hobs
  have heq : (fun p : Environment => rotate (digits p.1) p.2.2 e) =
      fun p => if e.2 = chainBlock (digits p.1) e.1 then
        finRotate (Geometry.capacity e.1+1) (p.2.2 e) else p.2.2 e := by
    funext p
    unfold rotate chainPerm
    split <;> rfl
  rw [heq]
  exact (hrotate.comp hval).ite hset hval

private theorem rotateField_measurable :
    Measurable (fun p : Environment => rotate (digits p.1) p.2.2) :=
  Measurable.of_eval rotateCoordinate_measurable

private theorem rotatePair_measurable : Measurable (Function.uncurry rotatePair) :=
  (measurable_fst.comp measurable_snd).prodMk rotateField_measurable

private theorem rotatePair_preserving (w : GridSeed) :
    MeasurePreserving (rotatePair w) (phaseLaw.prod edgeLaw) (phaseLaw.prod edgeLaw) :=
  (MeasurePreserving.id phaseLaw).prod (rotate_preserving (digits w))

theorem rotateEnvironment_preserving :
    MeasurePreserving rotateEnvironment environmentLaw environmentLaw :=
  (MeasurePreserving.id seedLaw).skew_product (g := rotatePair) rotatePair_measurable
    (Filter.Eventually.of_forall fun w => (rotatePair_preserving w).map_eq)

def rotateSource (s : Source) : Source := (s.1, rotateEnvironment s.2)

theorem rotateSource_preserving : MeasurePreserving rotateSource sourceLaw sourceLaw :=
  (MeasurePreserving.id cellLaw).prod rotateEnvironment_preserving

def goodEnvironment : Set Environment := {g | g.2.2 ∈ good (digits g.1)}

theorem goodEnvironment_measurable : MeasurableSet goodEnvironment := by
  rw [show goodEnvironment = (⋃ k : ℕ,
      {g : Environment | (g.2.2 (k,chainBlock (digits g.1) k)).val =
        Geometry.capacity k})ᶜ by
    ext g
    simp [goodEnvironment, good, atCapacity, ← Fin.val_inj]]
  refine (MeasurableSet.iUnion fun k => ?_).compl
  have h : Measurable (fun g : Environment =>
      (g.2.2 (k,chainBlock (digits g.1) k)).val) := by
    exact measurable_branch (Z := ℕ)
      (fun g : Environment => chainBlock (digits g.1) k)
      ((measurable_chainBlock k).comp measurable_fst)
      (fun b g => (g.2.2 (k,b)).val)
      (fun b => (measurable_of_countable (fun j : EdgeValue (k,b) => j.val)).comp
        ((measurable_pi_apply (X := EdgeValue) (k,b)).comp
          (measurable_snd.comp measurable_snd)))
  exact h (measurableSet_singleton _)

theorem goodEnvironment_pos : 0 < environmentLaw goodEnvironment := by
  have hsection (w : GridSeed) : (fun p : ShiftPhase × EdgeField => (w,p)) ⁻¹' goodEnvironment =
      Set.univ ×ˢ good (digits w) := by
    ext p
    simp [goodEnvironment]
  have hm := measurable_measure_prodMk_left
    (ν := phaseLaw.prod edgeLaw) goodEnvironment_measurable
  change 0 < (seedLaw.prod (phaseLaw.prod edgeLaw)) goodEnvironment
  rw [Measure.prod_apply goodEnvironment_measurable]
  apply (lintegral_pos_iff_support hm).mpr
  have hs : Function.support
      (fun w : GridSeed => (phaseLaw.prod edgeLaw)
        ((fun p : ShiftPhase × EdgeField => (w,p)) ⁻¹' goodEnvironment)) = Set.univ := by
    ext w
    rw [Function.mem_support, hsection, Measure.prod_prod, measure_univ, one_mul]
    exact iff_true_intro (good_pos (digits w)).ne'
  rw [hs, measure_univ]
  exact zero_lt_one

private theorem rootCorner_bounds (w : GridSeed) :
    (-(1024 : ℤ) < (corner (digits w) 0 (startBlock (digits w))).1 ∧
      (corner (digits w) 0 (startBlock (digits w))).1 ≤ 0) ∧
    (-(1024 : ℤ) < (corner (digits w) 0 (startBlock (digits w))).2 ∧
      (corner (digits w) 0 (startBlock (digits w))).2 ≤ 0) := by
  have h : (Geometry.side 0 : ℤ) = 1024 := by decide
  simp only [corner, startBlock, h, Prod.fst_add, Prod.snd_add]
  omega

private theorem rootSlot_in_ball (w : GridSeed) (p : ShiftPhase) (u : Plane)
    (hu : u ∈ unitCell) {i : ℕ} (hi : i < maxSlots 0) :
    pointAt (digits w) 0 (startBlock (digits w)) i + (latticePoint (phaseAsLattice p)+u)
      ∈ Metric.closedBall (0 : Plane) 2052 := by
  have hc := rootCorner_bounds w
  have hphase₁ : (p.1.val : ℝ) < 2 := by exact_mod_cast p.1.isLt
  have hphase₂ : (p.2.val : ℝ) < 2 := by exact_mod_cast p.2.isLt
  have hr := pointAt_in_cell (digits w) 0 (startBlock (digits w)) hi
  have hs : (Geometry.side 0 / 2 : ℕ) = 512 := by decide
  have hc₁ : (-(1024 : ℝ) < ((corner (digits w) 0 (startBlock (digits w))).1 : ℝ)) ∧
      ((corner (digits w) 0 (startBlock (digits w))).1 : ℝ) ≤ 0 := by exact_mod_cast hc.1
  have hc₂ : (-(1024 : ℝ) < ((corner (digits w) 0 (startBlock (digits w))).2 : ℝ)) ∧
      ((corner (digits w) 0 (startBlock (digits w))).2 : ℝ) ≤ 0 := by exact_mod_cast hc.2
  rcases hu with ⟨⟨hu₁,hu₂⟩,⟨hu₃,hu₄⟩⟩
  rcases hr with ⟨⟨hr₁,hr₂⟩,⟨hr₃,hr₄⟩⟩
  simp only [anchor, Routes.reservoirCoord, Routes.center, Geometry.reservoirSite, hs,
    Prod.fst_add, Prod.snd_add, Fin.val_mk, Nat.cast_zero, Nat.cast_ofNat, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat, Int.cast_one, add_zero] at hr₁ hr₂ hr₃ hr₄
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
    Real.norm_eq_abs, max_le_iff, abs_le, abs_le]
  simp only [latticePoint, phaseAsLattice, Prod.fst_add, Prod.snd_add, Int.cast_natCast]
  exact ⟨⟨by linarith [hc₁.1, Nat.cast_nonneg (α := ℝ) p.1.val],
    by linarith [hc₁.2]⟩,⟨by linarith [hc₂.1, Nat.cast_nonneg (α := ℝ) p.2.val],
    by linarith [hc₂.2]⟩⟩

theorem matchingLaw_not_rigid : ¬ NumberRigid matchingLaw := by
  let B : Set Plane := Metric.closedBall 0 2052
  have hB : IsCompact B := isCompact_closedBall _ _
  have hs : 0 < sourceLaw (unitCell ×ˢ goodEnvironment) := by
    rw [sourceLaw, Measure.prod_prod]
    have hc : cellLaw unitCell = 1 := by
      have hm : MeasurableSet unitCell := measurableSet_Ico.prod measurableSet_Ico
      have h : cellLaw Set.univ = 1 := measure_univ
      rw [cellLaw, Measure.restrict_apply_univ] at h
      rwa [cellLaw, Measure.restrict_apply hm, Set.inter_self]
    rw [hc, one_mul]
    exact goodEnvironment_pos
  apply not_numberRigid_of_transform sourceLaw sample measurable_sample rotateSource
    rotateSource_preserving _ hs B hB.isClosed.measurableSet hB.isBounded
  intro s hs
  rcases s with ⟨u,w,p,F⟩
  let D := digits w
  let x := startBlock D
  let before := occupied D (flowsOf F)
  let after := occupied D (flowsOf (rotate D F))
  let shift := latticePoint (phaseAsLattice p) + u
  have hgood : F ∈ good D := hs.2
  have hbefore (k : ℕ) (y : Lattice) :
      (before k y : ℤ) = AncestorCounts.count (hierarchy D) (fun l a => (F (l,a)).val) k y :=
    occupied_eq_count D (flowsOf F) k y
  have hafter (k : ℕ) (y : Lattice) :
      (after k y : ℤ) =
        AncestorCounts.count (hierarchy D) (fun l a => ((rotate D F) (l,a)).val) k y :=
    occupied_eq_count D (flowsOf (rotate D F)) k y
  have hb : before 0 x = after 0 x + 1 := by
    have he := rotate_reduces_start_count D F hgood x
    rw [if_pos rfl, ← hbefore, ← hafter] at he
    omega
  have hother : ∀ q : ℕ × Lattice, q ≠ (0,x) → before q.1 q.2 = after q.1 q.2 := by
    rintro ⟨k,y⟩ hn
    cases k with
    | zero =>
      have hne : y ≠ x := fun h => hn (by rw [h])
      have he := rotate_reduces_start_count D F hgood y
      rw [if_neg hne, sub_zero, ← hbefore, ← hafter] at he
      exact_mod_cast he.symm
    | succ k =>
      have he := rotate_preserves_upper_counts D F hgood k y
      rw [← hbefore, ← hafter] at he
      exact_mod_cast he.symm
  have hslot : after 0 x < maxSlots 0 := by
    have h := occupied_le_maxSlots D (flowsOf F) 0 x
    change before 0 x ≤ maxSlots 0 at h
    omega
  refine ⟨pointAt D 0 x (after 0 x) + shift, rootSlot_in_ball w p u hs.1 hslot, ?_, ?_⟩
  · have := (sample_simple_local (rotateSource (u,w,p,F))).2
    exact hB.measure_lt_top
  · rw [pointMeasure_sample, pointMeasure_sample]
    exact configuration_delete D shift 0 x hb hother

end Trial

namespace Routes

open Geometry Grid

def ShortHop (x y : Lattice) : Prop :=
  |y.1-x.1| ≤ 2 ∧ |y.2-x.2| ≤ 2

theorem walk_end (a b : ℤ) : walk a b (b-a).natAbs = b := by
  by_cases h : a ≤ b
  · have h' : 0 ≤ b-a := sub_nonneg.mpr h
    rw [walk, if_pos h, Int.natAbs_of_nonneg h']
    omega
  · have h' : 0 ≤ a-b := by omega
    rw [walk, if_neg h, ← Int.natAbs_neg, neg_sub, Int.natAbs_of_nonneg h']
    omega

theorem walk_next (a b : ℤ) (i : ℕ) :
    walk a b (i+1) = walk a b i + if a ≤ b then 1 else -1 := by
  simp only [walk]
  split_ifs <;> omega

theorem horizontal_head (a b y : ℤ) :
    (horizontalWalk a b y).head? = some (horizontalSite a y) := by
  simp [horizontalWalk, List.head?_eq_getElem?, List.getElem?_ofFn, walk]

theorem vertical_head (a b x : ℤ) :
    (verticalWalk a b x).head? = some (verticalSite x a) := by
  simp [verticalWalk, List.head?_eq_getElem?, List.getElem?_ofFn, walk]

theorem horizontal_last (a b y : ℤ) :
    (horizontalWalk a b y).getLast? = some (horizontalSite b y) := by
  have h : horizontalWalk a b y ≠ [] := by simp [horizontalWalk]
  rw [List.getLast?_eq_getLast h]
  change some ((List.ofFn fun i : Fin ((b-a).natAbs+1) => horizontalSite (walk a b i) y).getLast h) = _
  simp only [List.getLast_ofFn_succ, Fin.val_last, walk_end]

theorem vertical_last (a b x : ℤ) :
    (verticalWalk a b x).getLast? = some (verticalSite x b) := by
  have h : verticalWalk a b x ≠ [] := by simp [verticalWalk]
  rw [List.getLast?_eq_getLast h]
  change some ((List.ofFn fun i : Fin ((b-a).natAbs+1) => verticalSite x (walk a b i)).getLast h) = _
  simp only [List.getLast_ofFn_succ, Fin.val_last, walk_end]

theorem horizontal_chain (a b y : ℤ) : (horizontalWalk a b y).IsChain ShortHop := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [horizontalWalk, List.getElem_ofFn, ShortHop, horizontalSite, Fin.val_mk, walk_next]
  split_ifs <;> constructor <;> rw [abs_le] <;> constructor <;> omega

theorem vertical_chain (a b x : ℤ) : (verticalWalk a b x).IsChain ShortHop := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [verticalWalk, List.getElem_ofFn, ShortHop, verticalSite, Fin.val_mk, walk_next]
  split_ifs <;> constructor <;> rw [abs_le] <;> constructor <;> omega

def routeFirst (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) : Lattice :=
  horizontalSite (center D k (sourceBlock D p a)).1 (laneRow D p a)

def routeLast (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) : Lattice :=
  verticalSite (laneCol D p a) (center D (k+1) p).2

theorem route_head (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) :
    (route D p a).head? = some (routeFirst D p a) := by
  simp [route, routeFirst, List.head?_append, horizontal_head]

theorem route_last (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) :
    (route D p a).getLast? = some (routeLast D p a) := by
  simp [route, routeLast, List.getLast?_append, vertical_last]

theorem route_chain (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) :
    (route D p a).IsChain ShortHop := by
  rw [route, List.isChain_append]
  refine ⟨horizontal_chain _ _ _,vertical_chain _ _ _,?_⟩
  simp only [horizontal_last, vertical_head, Option.mem_def]
  intro x hx y hy
  simp only [Option.some.injEq] at hx hy
  subst x
  subst y
  simp [ShortHop, horizontalSite, verticalSite]

theorem route_length_le (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) :
    (route D p a).length ≤ 2 * side (k+1) := by
  have hs := (source_center_in_parent D p a).1
  have hp := (center_in_tile D (k+1) p).2
  have ⟨hx,hy⟩ := lane_intersection_in_parent D p a
  simp only [tile, Set.mem_Ico] at hs hp hx hy
  simp only [route, List.length_append, horizontalWalk, verticalWalk, List.length_ofFn]
  omega

theorem routeFirst_cast_to_center (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) :
    laneRow D p a = (center D k (sourceBlock D p a)).2 + laneOffset k a.hIndex := by
  unfold laneRow center sourceBlock Lane.horizontal
  rw [corner_child]
  have hi := a.col.isLt
  simp only [Prod.snd_add, Fin.val_mk]
  have he : (a.childIndex : ℤ)/4 = a.row.val := by
    simp only [Lane.childIndex, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    omega
  rw [he]
  push_cast
  ring

theorem routeLast_cast_to_center (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) :
    laneCol D p a = (center D (k+1) p).1 + laneOffset k a.vIndex := by
  simp [laneCol, center, Lane.vertical, Nat.cast_add, add_assoc]

end Routes

namespace Movement

open Geometry Grid Routes Placement

def energy (v : Plane) : ℝ≥0∞ := ENNReal.ofReal (v.1^2+v.2^2)

theorem energy_le {v : Plane} {r : ℝ} (h₁ : |v.1| ≤ r) (h₂ : |v.2| ≤ r) :
    energy v ≤ ENNReal.ofReal (2*r^2) := by
  unfold energy
  apply ENNReal.ofReal_le_ofReal
  have hr : 0 ≤ r := (abs_nonneg _).trans h₁
  have h₁' : v.1^2 ≤ r^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hr])
  have h₂' : v.2^2 ≤ r^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hr])
  linarith

theorem energy_shortHop {x y : Lattice} (h : ShortHop x y) :
    energy (latticePoint y-latticePoint x) ≤ 8 := by
  obtain ⟨hx,hy⟩ := h
  have hx' : |(y.1 : ℝ)-(x.1 : ℝ)| ≤ 2 := by exact_mod_cast hx
  have hy' : |(y.2 : ℝ)-(x.2 : ℝ)| ≤ 2 := by exact_mod_cast hy
  convert (energy_le (v := latticePoint y-latticePoint x) hx' hy') using 1 <;> norm_num

def jumpSize (k : ℕ) : ℕ := 16 * capacity k * spacing k + capacity k + 2

def jumpEnergy (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (8 * (jumpSize k : ℝ)^2)

theorem laneOffset_le_jump {k i : ℕ} (hi : i < 16 * capacity k) :
    laneOffset k i ≤ 16*capacity k*spacing k := by
  have hs : 2^k ≤ spacing k := by unfold spacing; rw [pow_succ]; omega
  calc
    laneOffset k i ≤ (i+1)*spacing k := by unfold laneOffset; rw [Nat.add_mul, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem jumpEnergy_bound {v : Plane} (k : ℕ)
    (h₁ : |v.1| ≤ 2*(jumpSize k : ℝ)) (h₂ : |v.2| ≤ 2*(jumpSize k : ℝ)) :
    energy v ≤ jumpEnergy k := by
  have h := energy_le h₁ h₂
  have he : 2*(2*(jumpSize k : ℝ))^2 = 8*(jumpSize k : ℝ)^2 := by ring
  simpa only [jumpEnergy, he] using h

theorem retained_energy (D : Digits) (F : Flows) (r : ReservoirLabel)
    (h : ¬ r.2.2.val < (F r.1 r.2.1).val) :
    energy (leave D F r-latticePoint (site D r)) ≤ jumpEnergy r.1 := by
  rcases r with ⟨k,x,i⟩
  let n := i.val-(F k x).val
  have hn : n < maxSlots k := by
    have hi := i.isLt
    cases k <;> simp only [maxSlots] <;> omega
  have hcap : (capacity k : ℝ) ≤ jumpSize k := by exact_mod_cast
    (show capacity k ≤ jumpSize k from by unfold jumpSize; omega)
  have hi : (i.val : ℝ) < capacity k := by exact_mod_cast i.isLt
  have hi₀ : (0 : ℝ) ≤ i.val := by positivity
  have hj : (2 : ℝ) ≤ jumpSize k := by exact_mod_cast (show 2 ≤ jumpSize k from by
    unfold jumpSize; omega)
  have ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩⟩ := pointAt_in_cell D k x hn
  simp only [anchor, reservoirCoord, reservoirSite, Fin.val_mk, Nat.cast_zero, add_zero,
    Int.cast_mul, Int.cast_add, Int.cast_ofNat] at hx₁ hx₂ hy₁ hy₂
  unfold leave
  rw [if_neg h]
  change energy (pointAt D k x n - latticePoint (reservoirCoord D k x i)) ≤ jumpEnergy k
  apply jumpEnergy_bound
  all_goals
    simp only [Prod.fst_sub, Prod.snd_sub, latticePoint, reservoirCoord, reservoirSite,
      Int.cast_natCast, Int.cast_mul, Int.cast_add, Int.cast_ofNat, abs_le]
    constructor <;> linarith

theorem departure_energy (D : Digits) (F : Flows) (r : ReservoirLabel) :
    energy (leave D F r-latticePoint (site D r)) ≤ jumpEnergy r.1 := by
  by_cases h : r.2.2.val < (F r.1 r.2.1).val
  · rcases r with ⟨k,x,i⟩
    let r : ReservoirLabel := ⟨k,x,i⟩
    have he : (path D (outRail D r)).headD (site D r) =
        routeFirst D (outRail D r).2.1 (outRail D r).2.2 := by
      rw [List.headD_eq_head?_getD]
      change ((route D (outRail D r).2.1 (outRail D r).2.2).head?).getD _ = _
      rw [route_head]
      rfl
    have hidx := (outRail D r).2.2.hIndex_lt
    change (outRail D r).2.2.hIndex < 4*capacity k at hidx
    have hcap₀ : 0 < capacity k := capacity_pos k
    have hidx' : (outRail D r).2.2.hIndex < 16*capacity k := hidx.trans_le (by omega)
    have hlo : (laneOffset k (laneOf (childIndexOf D k x) i).hIndex : ℝ) ≤
        16*capacity k*spacing k := by
      exact_mod_cast laneOffset_le_jump (k := k) hidx'
    have hlo₀ : (0 : ℝ) ≤ laneOffset k (laneOf (childIndexOf D k x) i).hIndex := by positivity
    have hi : (i.val : ℝ) < capacity k := by exact_mod_cast i.isLt
    have hi₀ : (0 : ℝ) ≤ i.val := by positivity
    change energy (leave D F r-latticePoint (site D r)) ≤ jumpEnergy k
    unfold leave
    rw [if_pos h, he]
    unfold routeFirst
    rw [routeFirst_cast_to_center, sourceBlock_outRail]
    apply jumpEnergy_bound
    all_goals
      simp only [Prod.fst_sub, Prod.snd_sub, latticePoint, horizontalSite, site, reservoirCoord,
        reservoirSite, Int.cast_natCast, Int.cast_mul, Int.cast_add, Int.cast_ofNat, abs_le,
        jumpSize, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.cast_one, r, outRail]
      constructor <;> linarith
  · exact retained_energy D F r h

theorem arrival_energy (D : Digits) (F : Flows) (r : Rail) (ha : active D F r) :
    energy (arrive D F r-latticePoint (routeLast D r.2.1 r.2.2)) ≤ jumpEnergy r.1 := by
  have hlo : (laneOffset r.1 r.2.2.vIndex : ℝ) ≤ 16*capacity r.1*spacing r.1 := by
    exact_mod_cast laneOffset_le_jump r.2.2.vIndex_lt
  have hlo₀ : (0 : ℝ) ≤ laneOffset r.1 r.2.2.vIndex := by positivity
  have hcap : (0 : ℝ) ≤ capacity r.1 := by positivity
  have ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩⟩ :=
    pointAt_in_cell D (r.1+1) r.2.1 (arrive_slot_lt D F r ha)
  change (anchor D (r.1+1) r.2.1).1 ≤ (arrive D F r).1 at hx₁
  change (arrive D F r).1 < (anchor D (r.1+1) r.2.1).1+1 at hx₂
  change (anchor D (r.1+1) r.2.1).2 ≤ (arrive D F r).2 at hy₁
  change (arrive D F r).2 < (anchor D (r.1+1) r.2.1).2+1 at hy₂
  simp only [anchor, reservoirCoord, reservoirSite, Fin.val_mk, Nat.cast_zero, add_zero,
    Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_one] at hx₁ hx₂ hy₁ hy₂
  apply jumpEnergy_bound
  all_goals
    simp only [routeLast, routeLast_cast_to_center, Prod.fst_sub, Prod.snd_sub, latticePoint,
      verticalSite, Int.cast_natCast, Int.cast_mul, Int.cast_add, Int.cast_ofNat, abs_le,
      jumpSize, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.cast_one]
    constructor <;> linarith

def entry (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) : Lattice :=
  site D (sourceLabel D ⟨k,p,a⟩)

def Bulk (D : Digits) (k : ℕ) (z : Lattice) : Prop :=
  ∃ p : Lattice, ∃ a : Lane k, z ∈ route D p a

def End (D : Digits) (k : ℕ) (z : Lattice) : Prop :=
  ∃ p : Lattice, ∃ a : Lane k, z = entry D p a ∨ z = routeLast D p a

open Classical in
def charge (D : Digits) (k : ℕ) (z : Lattice) : ℝ≥0∞ :=
  (if Bulk D k z then 8 else 0) + (if End D k z then jumpEnergy k else 0)

theorem energy_le_tsum_charge (D : Digits) (F : Flows) (z : Lattice) :
    energy (destination D F z-latticePoint z) ≤ ∑' k, charge D k z := by
  classical
  by_cases hs : ∃ r : ReservoirLabel, site D r = z
  · obtain ⟨r,rfl⟩ := hs
    have hEnd : End D r.1 (site D r) := by
      refine ⟨(outRail D r).2.1,(outRail D r).2.2,Or.inl ?_⟩
      change site D r = site D (sourceLabel D (outRail D r))
      rw [sourceLabel_outRail]
    rw [destination_at_site]
    refine (departure_energy D F r).trans (?_ : jumpEnergy r.1 ≤ _)
    have hle : jumpEnergy r.1 ≤ charge D r.1 (site D r) := by simp [charge,hEnd]
    exact hle.trans (ENNReal.le_tsum (f := fun k => charge D k (site D r)) r.1)
  · by_cases hr : ∃ r, active D F r ∧ z ∈ path D r
    · obtain ⟨r,ha,hz⟩ := hr
      have hBulk : Bulk D r.1 z := ⟨r.2.1,r.2.2,hz⟩
      let i : Fin (path D r).length := ⟨(path D r).idxOf z,List.idxOf_lt_length_iff.mpr hz⟩
      have hi : (pathFree D r i).val = z := List.getElem_idxOf i.isLt
      by_cases hn : i.val+1 < (path D r).length
      · have he := destination_path_step D F r ha i hn
        have hshort : ShortHop z ((path D r)[i.val+1]) := by
          rw [← hi]
          exact (List.isChain_iff_getElem.mp (route_chain D r.2.1 r.2.2)) i.val hn
        rw [hi] at he
        rw [he]
        exact (energy_shortHop hshort).trans
          ((by simp [charge, hBulk] : 8 ≤ charge D r.1 z).trans
            (ENNReal.le_tsum (f := fun k => charge D k z) r.1))
      · have hp : i = pathLast D r := Fin.ext (by
          have hlt := i.isLt
          change i.val = (path D r).length-1
          omega)
        have hl : (pathFree D r (pathLast D r)).val = routeLast D r.2.1 r.2.2 := by
          have he := route_last D r.2.1 r.2.2
          change (path D r).getLast? = _ at he
          rw [List.getLast?_eq_getLast (path_not_nil D r), List.getLast_eq_getElem] at he
          exact Option.some.inj he
        rw [hp] at hi
        have hEnd : End D r.1 z := ⟨r.2.1,r.2.2,Or.inr (hi.symm.trans hl)⟩
        have he := destination_path_last D F r ha
        rw [hi] at he
        have hzLast := hi.symm.trans hl
        have hen := arrival_energy D F r ha
        rw [← hzLast, ← he] at hen
        have hle : jumpEnergy r.1 ≤ charge D r.1 z := by simp [charge,hEnd]
        exact hen.trans (hle.trans (ENNReal.le_tsum (f := fun k => charge D k z) r.1))
    · simp [destination_at_idle D F z hs hr, energy, sub_self]

theorem entry_translate {D E : Digits} {d : Lattice} (A : Alignment D E d)
    {k : ℕ} (p : Lattice) (a : Lane k) :
    entry E (p+A.carry (k+1)) a = entry D p a+axisScale 2 d := by
  change reservoirCoord E k (sourceBlock E (p+A.carry (k+1)) a) a.index =
    reservoirCoord D k (sourceBlock D p a) a.index + _
  unfold sourceBlock
  rw [A.child_eq, reservoir_translate A]

theorem end_translate {D E : Digits} {d : Lattice} (A : Alignment D E d)
    {k : ℕ} (p : Lattice) (a : Lane k) :
    routeLast E (p+A.carry (k+1)) a = routeLast D p a+axisScale 2 d := by
  have h : laneCol E (p+A.carry (k+1)) a = laneCol D p a+d.1 := by
    simp [laneCol, A.corner_eq]
    ring
  unfold routeLast
  rw [h, center_translate A]
  apply Prod.ext <;> simp [axisScale, verticalSite] <;> ring

theorem bulk_translate {D E : Digits} {d : Lattice} (A : Alignment D E d) (k : ℕ) (z : Lattice) :
    Bulk E k (z+axisScale 2 d) ↔ Bulk D k z := by
  have h (p : Lattice) (a : Lane k) :
      z+axisScale 2 d ∈ route E (p+A.carry (k+1)) a ↔ z ∈ route D p a := by
    rw [route_translate A, List.mem_map]
    constructor
    · rintro ⟨w,hw,he⟩
      exact add_right_cancel he ▸ hw
    · exact fun hz => ⟨z,hz,rfl⟩
  constructor
  · rintro ⟨p,a,hp⟩
    exact ⟨p-A.carry (k+1),a,(h _ a).mp (by rwa [sub_add_cancel])⟩
  · rintro ⟨p,a,hp⟩
    exact ⟨p+A.carry (k+1),a,(h p a).mpr hp⟩

theorem jump_translate {D E : Digits} {d : Lattice} (A : Alignment D E d) (k : ℕ) (z : Lattice) :
    End E k (z+axisScale 2 d) ↔ End D k z := by
  have h (p : Lattice) (a : Lane k) :
      (z+axisScale 2 d = entry E (p+A.carry (k+1)) a ∨
        z+axisScale 2 d = routeLast E (p+A.carry (k+1)) a) ↔
      (z = entry D p a ∨ z = routeLast D p a) := by
    rw [entry_translate A, end_translate A, add_left_inj, add_left_inj]
  constructor
  · rintro ⟨p,a,hp⟩
    exact ⟨p-A.carry (k+1),a,(h _ a).mp (by rwa [sub_add_cancel])⟩
  · rintro ⟨p,a,hp⟩
    exact ⟨p+A.carry (k+1),a,(h p a).mpr hp⟩

theorem charge_translate {D E : Digits} {d : Lattice} (A : Alignment D E d) (k : ℕ) (z : Lattice) :
    charge E k (z+axisScale 2 d) = charge D k z := by
  classical
  simp only [charge, bulk_translate A, jump_translate A]

end Movement

namespace WindowBound

open Geometry Grid Routes Placement Movement

def sampleWindow (k : ℕ) : Finset Lattice :=
  let L : ℤ := 2 * side (k+1)
  (Finset.Ico 0 L).product (Finset.Ico 0 L)

def owners : Finset Lattice :=
  (Finset.Icc (-1 : ℤ) 0).product (Finset.Icc (-1 : ℤ) 0)

theorem sampleWindow_card (k : ℕ) : (sampleWindow k).card = (2*side (k+1))^2 := by
  have h : (2 : ℤ)*side (k+1) = ((2*side (k+1) : ℕ) : ℤ) := by push_cast; rfl
  simp only [sampleWindow, Finset.product_eq_sprod, Finset.card_product, Int.card_Ico, sub_zero,
    h, Int.toNat_natCast, pow_two]

theorem owners_card : owners.card = 4 := by decide

private theorem window_axis {s a x p q : ℤ} (hs : 0 < s) (ha : 0 ≤ a ∧ a < s)
    (hx : 0 ≤ x ∧ x < 2*s) (hp : 0 ≤ p ∧ p < 2)
    (hq : a+s*q ≤ (x-p)/2 ∧ (x-p)/2 < a+s*q+s) : -1 ≤ q ∧ q ≤ 0 := by
  constructor
  · by_contra! h
    have hmul := mul_le_mul_of_nonneg_left (show q ≤ -2 by omega) hs.le
    omega
  · by_contra! h
    have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) hs.le
    omega

theorem owner_of_window {D : Digits} {k : ℕ} {p q z : Lattice}
    (hoff : (0 ≤ (offset D (k+1)).1 ∧ (offset D (k+1)).1 < side (k+1)) ∧
      (0 ≤ (offset D (k+1)).2 ∧ (offset D (k+1)).2 < side (k+1)))
    (hp : (0 ≤ p.1 ∧ p.1 < 2) ∧ (0 ≤ p.2 ∧ p.2 < 2))
    (hz : z ∈ sampleWindow k)
    (ht : ((z-p).1 / 2,(z-p).2 / 2) ∈ tile D (k+1) q) : q ∈ owners := by
  have hs : (0 : ℤ) < side (k+1) := by exact_mod_cast side_pos (k+1)
  change z ∈ (Finset.Ico (0 : ℤ) (2*side (k+1))).product
    (Finset.Ico (0 : ℤ) (2*side (k+1))) at hz
  have hz' := Finset.mem_product.mp hz
  have hz₁ := Finset.mem_Ico.mp hz'.1
  have hz₂ := Finset.mem_Ico.mp hz'.2
  simp only [tile, Set.mem_prod, Set.mem_Ico, corner, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub] at ht
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (window_axis hs hoff.1 hz₁ hp.1 ht.1),
    Finset.mem_Icc.mpr (window_axis hs hoff.2 hz₂ hp.2 ht.2)⟩

theorem child_subset_parent (D : Digits) (k : ℕ) (p : Lattice) (j : Fin 16) :
    tile D k (child D k p j) ⊆ tile D (k+1) p := by
  intro z hz
  have hj : (j.val : ℤ) < 16 := by exact_mod_cast j.isLt
  have h₁ : 0 ≤ (j.val : ℤ) % 4 ∧ (j.val : ℤ) % 4 ≤ 3 := by omega
  have h₂ : 0 ≤ (j.val : ℤ) / 4 ∧ (j.val : ℤ) / 4 ≤ 3 := by omega
  have hs : (0 : ℤ) ≤ side k := by positivity
  rw [tile, corner_child] at hz
  rw [tile]
  simp only [Set.mem_prod, Set.mem_Ico, Prod.fst_add, Prod.snd_add, side_succ,
    Nat.cast_mul, Nat.cast_ofNat] at hz ⊢
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2,mul_nonneg hs h₁.1,mul_nonneg hs h₂.1,
      mul_le_mul_of_nonneg_left h₁.2 hs,mul_le_mul_of_nonneg_left h₂.2 hs]

theorem entry_in_parent (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) :
    ((entry D p a).1/2,(entry D p a).2/2) ∈ tile D (k+1) p := by
  have h := reservoir_in_tile D k (sourceBlock D p a) a.index
  apply child_subset_parent D k p ⟨a.childIndex,a.childIndex_lt⟩
  change (2*((center D k (sourceBlock D p a)).1+a.index.val)/2,
     (2*(center D k (sourceBlock D p a)).2+1)/2) ∈ tile D k (sourceBlock D p a)
  convert h using 2 <;> omega

theorem last_in_parent (D : Digits) {k : ℕ} (p : Lattice) (a : Lane k) :
    ((routeLast D p a).1/2,(routeLast D p a).2/2) ∈ tile D (k+1) p := by
  have h := route_last D p a
  exact route_in_parent D p a (List.mem_of_getLast? h)

def windowSupport (k : ℕ) (p : Lattice) (sites : Lattice → Lane k → List Lattice) :
    Finset Lattice :=
  owners.biUnion fun o =>
    (Finset.univ : Finset (Fin 16 × Fin (capacity k))).biUnion fun e =>
      ((sites o (laneOf e.1 e.2)).map (fun z => z+p)).toFinset

theorem mem_windowSupport {k : ℕ} {p q w : Lattice} {a : Lane k}
    {sites : Lattice → Lane k → List Lattice} (hq : q ∈ owners) (hw : w ∈ sites q a) :
    w+p ∈ windowSupport k p sites := by
  apply Finset.mem_biUnion.mpr
  refine ⟨q,hq,Finset.mem_biUnion.mpr ?_⟩
  refine ⟨(⟨a.childIndex,a.childIndex_lt⟩,a.index),Finset.mem_univ _,?_⟩
  rw [List.mem_toFinset, lane_key_inverse]
  exact List.mem_map.mpr ⟨w,hw,rfl⟩

theorem windowSupport_card (k : ℕ) (p : Lattice) (sites : Lattice → Lane k → List Lattice)
    (n : ℕ) (h : ∀ q a, (sites q a).length ≤ n) :
    (windowSupport k p sites).card ≤ 4*(16*capacity k)*n := by
  rw [windowSupport, mul_assoc, ← owners_card]
  apply Finset.card_biUnion_le_card_mul
  intro q _
  have hcard : (Finset.univ : Finset (Fin 16 × Fin (capacity k))).card = 16*capacity k := by simp
  rw [← hcard]
  apply Finset.card_biUnion_le_card_mul
  intro e _
  refine (List.toFinset_card_le _).trans ?_
  simpa only [List.length_map] using h q (laneOf e.1 e.2)

private theorem weighted_support_bound {S T : Finset Lattice} (P : Lattice → Prop)
    [DecidablePred P] (c : ℝ≥0∞) (h : ∀ z ∈ S, P z → z ∈ T) :
    (∑ z ∈ S, if P z then c else 0) ≤ (T.card : ℝ≥0∞)*c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  gcongr
  exact fun z hz => h z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2

def totalBound (k : ℕ) : ℝ≥0∞ :=
  ((4*(16*capacity k)*(2*side (k+1)) : ℕ) : ℝ≥0∞)*8 +
    ((4*(16*capacity k)*2 : ℕ) : ℝ≥0∞)*jumpEnergy k

theorem sum_charge_le (D : Digits) (k : ℕ) (p : Lattice)
    (hoff : (0 ≤ (offset D (k+1)).1 ∧ (offset D (k+1)).1 < side (k+1)) ∧
      (0 ≤ (offset D (k+1)).2 ∧ (offset D (k+1)).2 < side (k+1)))
    (hp : (0 ≤ p.1 ∧ p.1 < 2) ∧ (0 ≤ p.2 ∧ p.2 < 2)) :
    (∑ z ∈ sampleWindow k, charge D k (z-p)) ≤ totalBound k := by
  classical
  let bulkSites : Lattice → Lane k → List Lattice := fun q a => route D q a
  let jumpSites : Lattice → Lane k → List Lattice := fun q a => [entry D q a,routeLast D q a]
  have hb : ∀ z ∈ sampleWindow k, Bulk D k (z-p) → z ∈ windowSupport k p bulkSites := by
    intro z hz h
    obtain ⟨q,a,ha⟩ := h
    have hq := owner_of_window hoff hp hz (route_in_parent D q a ha)
    simpa only [sub_add_cancel] using mem_windowSupport (p := p) (sites := bulkSites) hq ha
  have hj : ∀ z ∈ sampleWindow k, End D k (z-p) → z ∈ windowSupport k p jumpSites := by
    intro z hz h
    obtain ⟨q,a,ha⟩ := h
    have hq : q ∈ owners := by
      rcases ha with he | he
      · exact owner_of_window hoff hp hz (he.symm ▸ entry_in_parent D q a)
      · exact owner_of_window hoff hp hz (he.symm ▸ last_in_parent D q a)
    have hw : z-p ∈ jumpSites q a := by simpa [jumpSites] using ha
    simpa only [sub_add_cancel] using mem_windowSupport (p := p) hq hw
  simp only [charge, Finset.sum_add_distrib, totalBound]
  apply add_le_add
  · apply (weighted_support_bound _ 8 hb).trans
    gcongr
    exact windowSupport_card k p bulkSites _ (fun q a => route_length_le D q a)
  · apply (weighted_support_bound _ (jumpEnergy k) hj).trans
    gcongr
    exact windowSupport_card k p jumpSites _ (fun _ _ => le_rfl)

end WindowBound

namespace Trial

open Geometry Grid Routes Placement Movement WindowBound RandomOffsets

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : MeasurableSpace TwoAdic := borel TwoAdic

theorem geometryAt_charge {D E : Digits} {k : ℕ}
    (h : geometryAt k D = geometryAt k E) (z : Lattice) :
    charge D k z = charge E k z := by
  classical
  have hr (p : Lattice) (a : Lane k) : route D p a = route E p a :=
    geometryAt_route ⟨k,p,a⟩ h
  obtain ⟨h₁,h₂,h₃⟩ := geometryAt_agree h
  have he (p : Lattice) (a : Lane k) : entry D p a = entry E p a := by
    simp [entry, site, sourceLabel, reservoirCoord, Routes.center, sourceBlock, child, corner, h₁,h₃]
  have hl (p : Lattice) (a : Lane k) : routeLast D p a = routeLast E p a := by
    simp [routeLast, laneCol, Routes.center, corner, h₂]
  simp_rw [charge, Bulk, End, hr, he, hl] <;> rfl

theorem measurable_grid_charge (k : ℕ) (z : Lattice) :
    Measurable (fun w : GridSeed => charge (digits w) k z) := by
  classical
  let f (c : LocalGeometry) : ℝ≥0∞ :=
    if h : ∃ w : GridSeed, geometryAt k (digits w) = c then charge (digits h.choose) k z else 0
  have hfun : (fun w : GridSeed => charge (digits w) k z) =
      f ∘ (fun w => geometryAt k (digits w)) := by
    funext w
    have hw : ∃ v : GridSeed, geometryAt k (digits v) = geometryAt k (digits w) := ⟨w,rfl⟩
    change _ = f (geometryAt k (digits w))
    dsimp only [f]
    rw [dif_pos hw]
    exact (geometryAt_charge hw.choose_spec z).symm
  rw [hfun]
  exact (measurable_of_countable f).comp (measurable_geometryAt k)

def chargeAt (k : ℕ) (z : Lattice) (g : Environment) : ℝ≥0∞ :=
  charge (digits g.1) k (z-phaseAsLattice g.2.1)

theorem chargeAt_measurable (k : ℕ) (z : Lattice) : Measurable (chargeAt k z) :=
  measurable_branch (fun g : Environment => g.2.1) (measurable_fst.comp measurable_snd)
    (fun p g => charge (digits g.1) k (z-phaseAsLattice p))
    (fun p => (measurable_grid_charge k (z-phaseAsLattice p)).comp measurable_fst)

theorem chargeAt_reindex (k : ℕ) (a z : Lattice) (g : Environment) :
    chargeAt k (a+z) (reindexEnvironment z g) = chargeAt k a g := by
  let p := g.2.1
  let d := phaseCarry z p
  have harg : a+z-phaseAsLattice (phaseShift z p) = (a-phaseAsLattice p)+axisScale 2 d := by
    have he := phaseCarry_eq z p
    apply Prod.ext
    · have hx := congrArg Prod.fst he
      simp only [Prod.fst_add, Prod.fst_sub, d] at hx ⊢
      omega
    · have hy := congrArg Prod.snd he
      simp only [Prod.snd_add, Prod.snd_sub, d] at hy ⊢
      omega
  change charge (digits (addSeed d g.1)) k (a+z-phaseAsLattice (phaseShift z p)) = _
  rw [harg, charge_translate (addSeed_alignment d g.1)]
  rfl

theorem chargeAt_integral_eq (k : ℕ) (z : Lattice) :
    (∫⁻ g, chargeAt k z g ∂environmentLaw) = ∫⁻ g, chargeAt k 0 g ∂environmentLaw := by
  rw [← (reindexEnvironment_preserving z).lintegral_comp (chargeAt_measurable k z)]
  exact lintegral_congr fun g => by simpa only [zero_add] using chargeAt_reindex k 0 z g

theorem chargeAt_window_bound (k : ℕ) (g : Environment) :
    (∑ z ∈ sampleWindow k, chargeAt k z g) ≤ totalBound k := by
  have h₁ := squareResidue_lt g.1.1 (k+1)
  have h₂ := squareResidue_lt g.1.2 (k+1)
  have hp₁ := g.2.1.1.isLt
  have hp₂ := g.2.1.2.isLt
  apply sum_charge_le
  · rw [offset_digits]
    dsimp only
    exact ⟨⟨by positivity,by exact_mod_cast h₁⟩,⟨by positivity,by exact_mod_cast h₂⟩⟩
  · simp only [phaseAsLattice]
    exact ⟨⟨by positivity,by exact_mod_cast hp₁⟩,⟨by positivity,by exact_mod_cast hp₂⟩⟩

private theorem charge_rate_bound (k : ℕ) :
    totalBound k ≤ ((sampleWindow k).card : ℝ≥0∞) *
      ENNReal.ofReal (MomentBound.majorant 1048576 k) := by
  let W : ℝ := capacity k
  let L : ℝ := side (k+1)
  let S : ℝ := spacing k
  let J : ℝ := jumpSize k
  let K : ℝ := (k : ℝ)+3
  have hW : 1 ≤ W := by
    dsimp [W]
    exact_mod_cast (capacity_pos k : 1 ≤ capacity k)
  have hWL : W ≤ K^2 := by
    dsimp [W,K,capacity]
    push_cast
    nlinarith [show 0 ≤ (k : ℝ) by positivity]
  have hS : 1 ≤ S := by
    have h : 0 < spacing k := by unfold spacing; positivity
    dsimp [S]
    exact_mod_cast (h : 1 ≤ spacing k)
  have hSL : S^2 ≤ L := by
    have h : (spacing k)^2 ≤ side (k+1) := by
      unfold spacing side
      rw [← pow_mul, mul_comm (k+1) 2, pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [S,L]
    exact_mod_cast h
  have hL : 0 < L := by dsimp [L]; exact_mod_cast side_pos (k+1)
  have hJ : 0 ≤ J := by positivity
  have hJ' : J ≤ 20*W*S := by
    have haux : W ≤ W*S := le_mul_of_one_le_right (by linarith) hS
    have hWS : 1 ≤ W*S := hW.trans haux
    change ((jumpSize k : ℕ) : ℝ) ≤ _
    push_cast [jumpSize]
    change 16*W*S+W+2 ≤ 20*W*S
    linarith
  have hJsq : J^2 ≤ 400*W^2*L := calc
    J^2 ≤ (20*W*S)^2 := by gcongr
    _ = 400*W^2*S^2 := by ring
    _ ≤ _ := by gcongr
  have hWL' : W ≤ W^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hW) (show 0 ≤ W^2 by positivity)]
  have hK : W^3 ≤ K^6 := calc
    _ ≤ (K^2)^3 := by gcongr
    _ = _ := by ring
  have hLinv : L * (1/4 : ℝ)^k = 4096 := by
    change ((4^(k+1+5) : ℕ) : ℝ)*(1/4 : ℝ)^k = _
    push_cast
    rw [show k+1+5 = k+6 by omega, pow_add, one_div, inv_pow]
    have hp : (4 : ℝ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hp]
    norm_num
  have hraw : 1024*W*L+1024*W*J^2 ≤
      4*L^2*(1048576*(K^6)*(1/4 : ℝ)^k) := calc
    _ ≤ 1024*W^3*L+1024*W*(400*W^2*L) :=
      add_le_add (by gcongr) (by gcongr)
    _ = 410624*W^3*L := by ring
    _ ≤ 410624*K^6*L := by gcongr
    _ ≤ 4*L^2*(1048576*K^6*(1/4 : ℝ)^k) := by
      have he : 4*L^2*(1048576*K^6*(1/4 : ℝ)^k) =
          (4*1048576*4096)*(K^6*L) := by
        rw [← hLinv]
        ring
      rw [he]
      nlinarith [show 0 ≤ K^6*L by positivity]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  -- Rewrite the finite tile charges as real polynomials before comparing.
  unfold totalBound jumpEnergy
  have h8 : (8 : ℝ≥0∞) = ENNReal.ofReal 8 := by norm_num
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    h8,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [sampleWindow_card, MomentBound.majorant]
  push_cast
  change (4*(16*W)*(2*L))*8+(4*(16*W)*2)*(8*J^2) ≤ (2*L)^2*(1048576*K^6*(1/4 : ℝ)^k)
  convert hraw using 1 <;> ring

theorem chargeAt_integral_bound (k : ℕ) :
    (∫⁻ g, chargeAt k 0 g ∂environmentLaw) ≤ ENNReal.ofReal (MomentBound.majorant 1048576 k) := by
  have h₁ := lintegral_mono (μ := environmentLaw) (chargeAt_window_bound k)
  rw [lintegral_finsetSum _ (fun z _ => chargeAt_measurable k z)] at h₁
  simp_rw [chargeAt_integral_eq k] at h₁
  rw [Finset.sum_const, nsmul_eq_mul, lintegral_const, measure_univ, mul_one] at h₁
  have h₂ := h₁.trans (charge_rate_bound k)
  have hcard : (sampleWindow k).card ≠ 0 := by
    rw [sampleWindow_card]
    unfold side
    positivity
  exact (ENNReal.mul_le_mul_iff_left (by exact_mod_cast hcard)
    (ENNReal.natCast_ne_top (sampleWindow k).card)).mp (by simpa only [mul_comm] using h₂)

theorem matchingLaw_finite_second_moment :
    (∫⁻ a, squaredDisplacement a ∂matchingLaw) < ∞ := by
  have hm : Measurable squaredDisplacement := by
    have hx : Measurable (fun a : MatchingSample => a.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    exact ((measurable_fst.comp hx).pow_const 2 |>.add ((measurable_snd.comp hx).pow_const 2)).ennreal_ofReal
  rw [matchingLaw, lintegral_map hm measurable_sample]
  have he : Measurable (fun g : Environment => energy (displacement g 0)) := by
    have hx := measurable_displacement_at 0
    exact ((measurable_fst.comp hx).pow_const 2 |>.add ((measurable_snd.comp hx).pow_const 2)).ennreal_ofReal
  change (∫⁻ s : Source, energy (displacement s.2 0) ∂cellLaw.prod environmentLaw) < ∞
  rw [(measurePreserving_snd (μ := cellLaw) (ν := environmentLaw)).lintegral_comp he]
  apply MomentBound.lintegral_finite environmentLaw _ (fun k => chargeAt k 0)
    (fun k => (chargeAt_measurable k 0).aemeasurable) 1048576 _ chargeAt_integral_bound
  intro g
  exact energy_le_tsum_charge (digits g.1) (flowsOf g.2.2) (0-phaseAsLattice g.2.1)

end Trial

end PhysicsCommons.PC006508

open PhysicsCommons.PC006508 in
theorem exists_non_number_rigid_stationary_l2_perturbed_lattice :
    ∃ μ : Measure MatchingSample, IsStationaryL2Matching μ ∧ ¬ NumberRigid μ := by
  exact ⟨Trial.matchingLaw, ⟨Trial.matchingLaw_probability, Trial.matchingLaw_uniform_shift,
    Trial.matchingLaw_stationary, Trial.matchingLaw_simple_local, Trial.matchingLaw_unit_intensity,
    Trial.matchingLaw_finite_second_moment⟩, Trial.matchingLaw_not_rigid⟩


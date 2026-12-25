import Betti.Optimize

/-! Global minimization, with the one local homology input stated explicitly. -/
noncomputable section
namespace Betti.Tree
open Finset Real Mixed Filter Metric
open scoped Topology
universe u
variable {n : ℕ} {M K : Type u} [MetricSpace M] [Field K] (T : Tree n M)
  (proj : H₂ K M →ₗ[K] Space n K)

abbrev Code (n m : ℕ) := (Label n → Fin (m+1)) × (Fin m → Label n → Finset (Label n))

def code (m : ℕ) : Code n m :=
  (fun a => ⟨min (T.stop a) m, Nat.lt_succ_of_le (min_le_right _ _)⟩, fun i => T.Z i.val)

theorem code_eq {m : ℕ} {U : Tree n M} (ht : ∀ a, T.stop a < m)
    (hu : ∀ a, U.stop a < m) (h : T.code m = U.code m) :
    T.stop = U.stop ∧ T.Z = U.Z := by
  have hs : T.stop = U.stop := by
    funext a
    have hh := congrArg (fun z : Code n m => (z.1 a).val) h
    simpa only [code, min_eq_left (ht a).le, min_eq_left (hu a).le] using hh
  have hz : ∀ i < m, T.Z i = U.Z i :=
    fun i hi => congrArg (fun z : Code n m => z.2 ⟨i,hi⟩) h
  refine ⟨hs,?_⟩
  funext i a
  rcases lt_or_ge i m with hi|hi
  · rw [hz _ hi]
  · rw [T.repeated a _ ((ht a).le.trans hi), U.repeated a _ ((hu a).le.trans hi),
      hz _ (ht a), hs]

theorem move_valid {U : Tree n M} (h : U.Supports proj) (hD : U.D = T.D)
    (hs : T.stop = U.stop) (hz : T.Z = U.Z) : U.config ∈ T.valid proj := by
  have he : T.valid proj = U.valid proj := by
    unfold valid
    rw [hz, hs, hD]
  rw [he]
  exact U.valid_self proj h

theorem objective_eq {U : Tree n M} (hD : U.D = T.D)
    (hs : T.stop = U.stop) (hz : T.Z = U.Z) :
    T.objective U.config = U.cost := by
  have h : ∀ a, T.stop a < T.N := T.horizon
  rw [U.cost_range T.N (hs ▸ h)]
  unfold objective costAt price d dev config R s gain entropy logsize
  rw [hD, hs, hz]

variable [CompactSpace M]

/-- One optimal placement per realized discrete shape. -/
theorem optimize_shape (hsup : T.Supports proj) (m : ℕ) (ht : ∀ a, T.stop a < m) :
    ∃ S : Tree n M, S.D = T.D ∧ S.Supports proj ∧
    ∀ U : Tree n M, U.D = T.D → U.Supports proj → (∀ a, U.stop a < m) →
      T.code m = U.code m → S.cost ≤ U.cost := by
  obtain ⟨x, hx, hx'⟩ := (T.compact_valid proj).exists_isMinOn
    ⟨_,T.valid_self proj hsup⟩ T.continuous_objective.continuousOn
  refine ⟨T.changeConfig proj x hx, rfl, hx.2.1, ?_⟩
  intro U hD hp hu he
  obtain ⟨hs,hz⟩ := T.code_eq ht hu he
  rw [cost_changed, ← T.objective_eq hD hs hz]
  exact hx' (T.move_valid proj hp hD hs hz)

theorem optimize_bounded (hsup : T.Supports proj) (m : ℕ) (ht : ∀ a, T.stop a < m) :
    ∃ S : Tree n M, S.D = T.D ∧ S.Supports proj ∧
    ∀ U : Tree n M, U.D = T.D → U.Supports proj → (∀ a, U.stop a < m) →
      S.cost ≤ U.cost := by
  classical
  let I : Set (Code n m) := {i | ∃ U : Tree n M, U.D = T.D ∧ U.Supports proj ∧
      (∀ a, U.stop a < m) ∧ U.code m = i}
  have H' (i : I) : ∃ S : Tree n M, S.D = T.D ∧ S.Supports proj ∧
      ∀ U : Tree n M, U.D = T.D → U.Supports proj → (∀ a, U.stop a < m) →
      U.code m = i.val → S.cost ≤ U.cost := by
    obtain ⟨U,hD,hp,hu,he⟩ := i.property
    obtain ⟨S,hD',hp',hs⟩ := U.optimize_shape proj hp m hu
    exact ⟨S,hD'.trans hD,hp',fun V hv hV hk hh =>
      hs V (hv.trans hD.symm) hV hk (he.trans hh.symm)⟩
  choose S hs using H'
  let i₀ : I := ⟨T.code m,T,rfl,hsup,ht,rfl⟩
  letI := Fintype.ofFinite I
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image univ (fun i : I => (S i).cost) ⟨i₀, mem_univ _⟩
  refine ⟨S i,(hs i).1,(hs i).2.1,?_⟩
  intro U hD hp hu
  let j : I := ⟨U.code m,U,hD,hp,hu,rfl⟩
  exact (hi j (mem_univ _)).trans ((hs j).2.2 U hD hp hu rfl)

/-- Local zero images suffice for a uniform lower bound on all nonzero
supports, including supports at cutoff radii. -/
theorem positive_radius (hl : ∀ x, Wplus proj x 0 = ⊥) (D : ℝ) :
    ∃ δ > 0, ∀ x r, 0 ≤ r → r ≤ D → Wplus proj x r ≠ ⊥ → δ ≤ r := by
  let A := {p : M × ℝ | Wplus proj p.1 p.2 ≠ ⊥}
  have hc : IsClosed A := by
    rw [isClosed_iff_frequently]
    intro p hp
    obtain ⟨q,hq,hle⟩ := (hp.and_eventually (support_eventually_le proj p)).exists
    exact fun h => hq (bot_unique (hle.trans h.le))
  let S := (Set.univ ×ˢ Set.Icc (0:ℝ) D) ∩ A
  have hs : IsCompact S := (isCompact_univ.prod isCompact_Icc).inter_right hc
  by_cases g : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hs.exists_isMinOn g continuous_snd.continuousOn
    have h : 0 < p.2 := by
      apply lt_of_le_of_ne hp.1.2.1
      intro h0
      apply hp.2
      rw [← h0,hl]
    exact ⟨p.2,h,fun x r hr hd hne => hmin (show (x,r) ∈ S from ⟨⟨trivial,hr,hd⟩,hne⟩)⟩
  · exact ⟨1,zero_lt_one,fun x r hr hd hne => (g ⟨(x,r),⟨trivial,hr,hd⟩,hne⟩).elim⟩

omit [CompactSpace M] in
theorem nontrivial_support (hs : T.Supports proj) (a : Label n) :
    Wplus proj (T.X a) (T.r a) ≠ ⊥ := by
  obtain ⟨B,hB⟩ := hs
  intro h
  exact B.ne_zero a (Submodule.mem_bot K |>.mp (h ▸ hB a))

theorem bounded_height (hl : ∀ x, Wplus proj x 0 = ⊥) :
    ∃ m : ℕ, ∀ U : Tree n M, U.D = T.D → U.Supports proj →
      U.cost ≤ T.cost → ∀ a, U.stop a < m := by
  obtain ⟨δ,hδ,hr⟩ := positive_radius proj hl T.D
  have hq : 1 < 4*q := by nlinarith only [q_sq, q_nonneg]
  have hD := T.Dpos
  have hpos : 0 < (δ/T.D)^2 := by positivity
  obtain ⟨m,hm⟩ := (eventually_atTop.1 ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually
    (eventually_gt_atTop ((testRank n : ℝ)*T.cost / (δ/T.D)^2))))
  refine ⟨m, ?_⟩
  intro U he hs hc a
  by_contra! h
  have hstrict := (div_lt_iff₀ hpos).mp (hm _ h)
  have hrad := hr (U.X a) (U.r a) (U.rnn a) ((U.rle a).trans_eq he)
    (U.nontrivial_support proj hs a)
  have hu := U.radial_price a
  rw [he] at hu
  have hle := (hu.trans (U.price_le a)).trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  apply (not_le.mpr hstrict)
  refine le_trans ?_ hle
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hrad hD.le) 2)
    (pow_nonneg (zero_le_one.trans hq.le) _)

theorem minimize (hs : T.Supports proj) (hl : ∀ x, Wplus proj x 0 = ⊥) :
    ∃ U : Tree n M, U.D = T.D ∧ U.Minimal proj := by
  obtain ⟨m,hm⟩ := T.bounded_height proj hl
  have ht := hm T rfl hs le_rfl
  obtain ⟨S,hD,hp,hc⟩ := T.optimize_bounded proj hs m ht
  refine ⟨S,hD,hp,?_⟩
  intro U he hu
  have g := he.trans hD
  rcases le_total T.cost U.cost with h|h
  · exact (hc T rfl hs ht).trans h
  · exact hc U g hu (hm U g hu h)

def rootTree (n : ℕ) (x : M) : Tree n M where
  Z _ _ := univ
  mem _ _ := mem_univ _
  same _ _ _ _ := rfl
  nested _ _ _ _ := fun _ h => h
  N := 1
  stop _ := 0
  horizon _ := zero_lt_one
  root _ := rfl
  repeated _ _ _ := rfl
  X _ := x
  r _ := Metric.diam (Set.univ : Set M) + 1
  rnn _ := add_nonneg Metric.diam_nonneg zero_le_one
  leaf _ _ _ := ⟨rfl,rfl,rfl⟩
  z _ _ := x
  onCell _ _ _ _ := rfl
  best _ _ _ := sum_le_sum fun _ _ => by simp
  D := Metric.diam (Set.univ : Set M) + 1
  Dpos := add_pos_of_nonneg_of_pos Metric.diam_nonneg zero_lt_one
  diam a b := (dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ a) (Set.mem_univ b)).trans
    (le_add_of_nonneg_right zero_le_one)
  rle _ := le_rfl

theorem exists_minimal [Nonempty M] (h : Function.Surjective proj)
    (hl : ∀ x, Wplus proj x 0 = ⊥) : ∃ U : Tree n M, U.Minimal proj := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have ha : (rootTree n x).Supports proj := by
    refine ⟨Pi.basisFun K (Label n), fun a => ?_⟩
    apply Wplus_mono proj (x := x) (r := Metric.diam (Set.univ : Set M))
    · change Metric.diam (Set.univ : Set M) + dist x x ≤ Metric.diam (Set.univ : Set M) + 1
      simp
    · rw [Wplus_diam proj h x]
      trivial
  obtain ⟨U,_,hu⟩ := minimize _ proj ha hl
  exact ⟨U, hu⟩

end Betti.Tree

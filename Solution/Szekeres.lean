module

public import Solution.Defs

@[expose] public section

open Filter Asymptotics

namespace Erdos902
section SzekeresProof

/-! ### Section 1: Szekeres–Szekeres Lower Bound `(n + 2) * 2 ^ (n - 1) - 1 ≤ m` -/

private noncomputable def witnesses {m : ℕ} (G : Digraph (Fin m)) (E : Finset (Fin m)) :
    Finset (Fin m) :=
  by
    classical
    exact Finset.univ.filter (fun x => x ∉ E ∧ ∀ e ∈ E, G.Adj x e)

private lemma mem_witnesses {m : ℕ} (G : Digraph (Fin m)) (E : Finset (Fin m)) (x : Fin m) :
    x ∈ witnesses G E ↔ x ∉ E ∧ ∀ e ∈ E, G.Adj x e := by
  classical
  simp [witnesses]

private lemma witnesses_nonempty_of_le {m n : ℕ} {G : Digraph (Fin m)}
    (hm : n ≤ m) (hS : HasPropertyS G n) {E : Finset (Fin m)} (hE : E.card ≤ n) :
    (witnesses G E).Nonempty := by
  have hle : n ≤ Fintype.card (Fin m) := by simpa using hm
  obtain ⟨E', hEE', hE'card⟩ := Finset.exists_superset_card_eq hE hle
  obtain ⟨x, hxE', hxadj⟩ := hS E' hE'card
  refine ⟨x, (mem_witnesses G E x).2 ⟨fun hxE => hxE' (hEE' hxE), fun e he => hxadj e (hEE' he)⟩⟩

private lemma card_witnesses_ge {m n : ℕ} {G : Digraph (Fin m)}
    (hn : 1 ≤ n) (hm : n ≤ m) (hG : G.IsTournament) (hS : HasPropertyS G n)
    {E : Finset (Fin m)} (hE : E.card = n - 1) :
    n + 1 ≤ (witnesses G E).card := by
  by_contra hlt
  push Not at hlt
  have hWle : (witnesses G E).card ≤ n := Nat.lt_succ_iff.mp hlt
  have hWne : (witnesses G E).Nonempty :=
    witnesses_nonempty_of_le hm hS (by omega)
  obtain ⟨y₀, hy₀⟩ := hWne
  obtain ⟨w, hw⟩ := witnesses_nonempty_of_le hm hS hWle
  rw [mem_witnesses] at hw
  have hwE : w ∉ E := by
    intro hw_in_E
    have hy₀' := (mem_witnesses G E y₀).1 hy₀
    have hwy₀ : G.Adj w y₀ := hw.2 y₀ hy₀
    have hy₀w : G.Adj y₀ w := hy₀'.2 w hw_in_E
    have hne : w ≠ y₀ := fun h => hw.1 (h ▸ hy₀)
    exact ((hG.2 w y₀ hne).1 hwy₀) hy₀w
  let E' : Finset (Fin m) := insert w E
  have hE'card : E'.card = n := by
    rw [Finset.card_insert_of_notMem hwE, hE]
    omega
  obtain ⟨z, hzE', hzadj⟩ := hS E' hE'card
  have hzE : z ∉ E := fun h => hzE' (Finset.mem_insert_of_mem h)
  have hzW : z ∈ witnesses G E :=
    (mem_witnesses G E z).2 ⟨hzE, fun e he => hzadj e (Finset.mem_insert_of_mem he)⟩
  have hwz : G.Adj w z := hw.2 z hzW
  have hzw : G.Adj z w := hzadj w (Finset.mem_insert_self w E)
  have hne : w ≠ z := fun h => hzE' (h ▸ Finset.mem_insert_self w E)
  exact ((hG.2 w z hne).1 hwz) hzw

private lemma exists_small_in_deg {m : ℕ} (G : Digraph (Fin m)) (hG : G.IsTournament)
    (W : Finset (Fin m)) (hW : W.Nonempty) :
    ∃ v ∈ W, by
      classical
      exact 2 * (W.filter (fun x => G.Adj x v)).card + 1 ≤ W.card := by
  classical
  have hsum_eq :
      ∑ v ∈ W, (W.filter (fun x => G.Adj x v)).card +
      ∑ v ∈ W, (W.filter (fun x => G.Adj v x)).card = W.card * (W.card - 1) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ v ∈ W,
        (W.filter (fun x => G.Adj x v)).card + (W.filter (fun x => G.Adj v x)).card =
        W.card - 1 := by
      intro v hv
      have hdisj : Disjoint (W.filter (fun x => G.Adj x v)) (W.filter (fun x => G.Adj v x)) := by
        rw [Finset.disjoint_filter]
        intro x _ hxv hvx
        by_cases h : x = v
        · subst h; exact hG.1 x hxv
        · exact ((hG.2 x v h).1 hxv) hvx
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion :
          W.filter (fun x => G.Adj x v) ∪ W.filter (fun x => G.Adj v x) = W.erase v := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro (⟨hxW, hxv⟩ | ⟨hxW, hvx⟩)
          · refine ⟨fun h => ?_, hxW⟩
            subst h; exact hG.1 x hxv
          · refine ⟨fun h => ?_, hxW⟩
            subst h; exact hG.1 x hvx
        · rintro ⟨hxv, hxW⟩
          by_cases h : G.Adj x v
          · exact Or.inl ⟨hxW, h⟩
          · exact Or.inr ⟨hxW, (hG.2 v x hxv.symm).2 h⟩
      rw [hunion, Finset.card_erase_of_mem hv]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hswap :
      ∑ v ∈ W, (W.filter (fun x => G.Adj v x)).card =
      ∑ v ∈ W, (W.filter (fun x => G.Adj x v)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, ← two_mul] at hsum_eq
  by_contra h
  push Not at h
  have hge : ∀ v ∈ W, W.card ≤ 2 * (W.filter (fun x => G.Adj x v)).card := fun v hv =>
    Nat.le_of_lt_succ (h v hv)
  have hsum_ge : W.card * W.card ≤ 2 * ∑ v ∈ W, (W.filter (fun x => G.Adj x v)).card := by
    rw [Finset.mul_sum]
    calc
      W.card * W.card = ∑ _v ∈ W, W.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ W, 2 * (W.filter (fun x => G.Adj x v)).card := Finset.sum_le_sum hge
  rw [hsum_eq] at hsum_ge
  have hpos : 0 < W.card := hW.card_pos
  have hlt : W.card * (W.card - 1) < W.card * W.card :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hpos Nat.one_pos) hpos
  omega

private lemma exists_set_witnesses_bound {m n : ℕ} {G : Digraph (Fin m)}
    (hm : n ≤ m) (hG : G.IsTournament) (hS : HasPropertyS G n) :
    ∀ i ≤ n, ∃ E : Finset (Fin m), E.card = i ∧ 2 ^ i * ((witnesses G E).card + 1) ≤ m + 1 := by
  classical
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨∅, rfl, ?_⟩
    have hW : witnesses G ∅ = Finset.univ := by
      ext x
      simp [mem_witnesses]
    rw [hW, Finset.card_univ, Fintype.card_fin]
    omega
  | succ i ih =>
    intro hi
    obtain ⟨E, hEcard, hEbound⟩ := ih (Nat.le_of_succ_le hi)
    have hWne : (witnesses G E).Nonempty :=
      witnesses_nonempty_of_le hm hS (by omega)
    obtain ⟨v, hvW, hvdeg⟩ := exists_small_in_deg G hG (witnesses G E) hWne
    have hvE : v ∉ E := ((mem_witnesses G E v).1 hvW).1
    refine ⟨insert v E, by rw [Finset.card_insert_of_notMem hvE, hEcard], ?_⟩
    have hsub : witnesses G (insert v E) ⊆ (witnesses G E).filter (fun x => G.Adj x v) := by
      intro x hx
      rw [mem_witnesses] at hx
      rw [Finset.mem_filter, mem_witnesses]
      refine ⟨⟨fun hxE => hx.1 (Finset.mem_insert_of_mem hxE),
        fun e he => hx.2 e (Finset.mem_insert_of_mem he)⟩,
        hx.2 v (Finset.mem_insert_self v E)⟩
    have hcard_le :
        (witnesses G (insert v E)).card ≤ ((witnesses G E).filter (fun x => G.Adj x v)).card :=
      Finset.card_le_card hsub
    have hstep : 2 * ((witnesses G (insert v E)).card + 1) ≤ (witnesses G E).card + 1 := by
      omega
    calc
      2 ^ (i + 1) * ((witnesses G (insert v E)).card + 1)
          = 2 ^ i * (2 * ((witnesses G (insert v E)).card + 1)) := by ring
      _ ≤ 2 ^ i * ((witnesses G E).card + 1) := Nat.mul_le_mul_left _ hstep
      _ ≤ m + 1 := hEbound

private lemma szekeres_bound_of_hasPropertyS {m n : ℕ} {G : Digraph (Fin m)}
    (hn : 1 ≤ n) (hm : n ≤ m) (hG : G.IsTournament) (hS : HasPropertyS G n) :
    (n + 2) * 2 ^ (n - 1) - 1 ≤ m := by
  obtain ⟨E, hEcard, hEbound⟩ :=
    exists_set_witnesses_bound hm hG hS (n - 1) (Nat.sub_le n 1)
  have hWge : n + 1 ≤ (witnesses G E).card := card_witnesses_ge hn hm hG hS hEcard
  have hmul : 2 ^ (n - 1) * (n + 2) ≤ m + 1 := by
    calc
      2 ^ (n - 1) * (n + 2) ≤ 2 ^ (n - 1) * ((witnesses G E).card + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      _ ≤ m + 1 := hEbound
  have hcomm : (n + 2) * 2 ^ (n - 1) ≤ m + 1 := by linarith
  omega

/-! ### Section 2: Existence of a Tournament with Property `S_n` for Every `n` -/

private abbrev PairIdx (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

private def tournamentOfBits {m : ℕ} (t : PairIdx m → Bool) : Digraph (Fin m) where
  Adj u v :=
    if h : u < v then t ⟨(u, v), h⟩ = true
    else if h' : v < u then t ⟨(v, u), h'⟩ = false
    else False

private lemma tournamentOfBits_isTournament {m : ℕ} (t : PairIdx m → Bool) :
    (tournamentOfBits t).IsTournament := by
  refine ⟨fun v => by simp [tournamentOfBits], fun u v huv => ?_⟩
  rcases lt_or_gt_of_ne huv with h | h
  · have hnot : ¬ v < u := not_lt_of_gt h
    simp [tournamentOfBits, h, hnot]
  · have hnot : ¬ u < v := not_lt_of_gt h
    simp [tournamentOfBits, h, hnot]

private lemma card_bad_tournaments {m n : ℕ} (E : Finset (Fin m)) (hE : E.card = n) :
    by
      classical
      exact
        (Finset.univ.filter (fun t : PairIdx m → Bool =>
          ¬ ∃ x ∉ E, ∀ e ∈ E, (tournamentOfBits t).Adj x e)).card * (2 ^ n) ^ (m - n) =
        Fintype.card (PairIdx m → Bool) * (2 ^ n - 1) ^ (m - n) := by
  classical
  let isCross (p : PairIdx m) : Prop :=
    (p.1.1 ∈ E ∧ p.1.2 ∉ E) ∨ (p.1.1 ∉ E ∧ p.1.2 ∈ E)
  let I_cross := {p : PairIdx m // isCross p}
  let I_rest := {p : PairIdx m // ¬ isCross p}
  let V_out := {x : Fin m // x ∉ E}
  let V_in := {e : Fin m // e ∈ E}
  have hcard_in : Fintype.card V_in = n := by
    rw [Fintype.card_coe, hE]
  have hcard_out : Fintype.card V_out = m - n := by
    have : Fintype.card V_out = (Finset.univ \ E).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp
    rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hE]
  -- Bijection between V_out × V_in and I_cross
  let eCross : V_out × V_in ≃ I_cross :=
    { toFun := fun ⟨x, e⟩ =>
        if h : x.1 < e.1 then
          ⟨⟨(x.1, e.1), h⟩, Or.inr ⟨x.2, e.2⟩⟩
        else
          ⟨⟨(e.1, x.1), lt_of_le_of_ne (not_lt.mp h) (fun heq => x.2 (by dsimp at heq; rw [← heq]; exact e.2))⟩,
            Or.inl ⟨e.2, x.2⟩⟩
      invFun := fun p =>
        if h : p.1.1.1 ∈ E then
          ⟨⟨p.1.1.2, by
            rcases p.2 with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2
            · exact absurd h h1⟩, ⟨p.1.1.1, h⟩⟩
        else
          ⟨⟨p.1.1.1, h⟩, ⟨p.1.1.2, by
            rcases p.2 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 h
            · exact h2⟩⟩
      left_inv := by
        rintro ⟨⟨x, hx⟩, ⟨e, he⟩⟩
        by_cases h : x < e
        · simp [h, hx]
        · simp [h, he]
      right_inv := by
        rintro ⟨⟨⟨u, v⟩, huv⟩, hp⟩
        rcases hp with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have hnot : ¬ v < u := not_lt_of_gt huv
          simp [hu, hnot]
        · simp [hu, huv] }
  -- Equivalence on functions PairIdx m → Bool, flipping orientation on cross edges so `true` = `x beats e`
  let eFun : (PairIdx m → Bool) ≃ (I_rest → Bool) × (V_out → V_in → Bool) :=
    { toFun := fun t =>
        (fun r => t r.1,
         fun x e =>
           if h : x.1 < e.1 then t ⟨(x.1, e.1), h⟩
           else !(t ⟨(e.1, x.1), lt_of_le_of_ne (not_lt.mp h) (fun heq => x.2 (by dsimp at heq; rw [← heq]; exact e.2))⟩))
      invFun := fun ⟨fRest, fCross⟩ p =>
        if hp : isCross p then
          let xe := eCross.symm ⟨p, hp⟩
          if _ : xe.1.1 < xe.2.1 then fCross xe.1 xe.2
          else !(fCross xe.1 xe.2)
        else
          fRest ⟨p, hp⟩
      left_inv := by
        intro t
        funext p
        by_cases hp : isCross p
        · rcases p with ⟨⟨u, v⟩, huv⟩
          rcases hp with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · have hnot : ¬ v < u := not_lt_of_gt huv
            simp [eCross, hu, hv, hnot, isCross]
          · simp [eCross, hu, hv, huv, isCross]
        · simp [hp]
      right_inv := by
        rintro ⟨fRest, fCross⟩
        apply Prod.ext
        · funext r
          simp [r.2]
        · funext x e
          by_cases h : x.1 < e.1
          · have hcross : isCross ⟨(x.1, e.1), h⟩ := Or.inr ⟨x.2, e.2⟩
            simp [eCross, h, hcross, x.2]
          · have hlt : e.1 < x.1 := lt_of_le_of_ne (not_lt.mp h) (fun heq => x.2 (heq ▸ e.2))
            have hcross : isCross ⟨(e.1, x.1), hlt⟩ := Or.inl ⟨e.2, x.2⟩
            simp [eCross, h, hcross, e.2] }
  -- Characterize bad tournaments under eFun
  have hbad_iff : ∀ t : PairIdx m → Bool,
      (¬ ∃ x ∉ E, ∀ e ∈ E, (tournamentOfBits t).Adj x e) ↔
      ∀ x : V_out, (eFun t).2 x ≠ (fun _ => true) := by
    intro t
    constructor
    · intro hno x hEq
      apply hno
      refine ⟨x.1, x.2, fun e he => ?_⟩
      have hval := congr_fun hEq ⟨e, he⟩
      simp only [eFun, Equiv.coe_fn_mk] at hval
      by_cases h : x.1 < e
      · simp [tournamentOfBits, h] at hval ⊢
        exact hval
      · have hlt : e < x.1 := lt_of_le_of_ne (not_lt.mp h) (fun heq => x.2 (heq ▸ he))
        simp [tournamentOfBits, h, hlt] at hval ⊢
        exact hval
    · intro hall ⟨x, hx, hadj⟩
      apply hall ⟨x, hx⟩
      funext ⟨e, he⟩
      have hxe := hadj e he
      simp only [eFun, Equiv.coe_fn_mk]
      by_cases h : x < e
      · simp [tournamentOfBits, h] at hxe ⊢
        exact hxe
      · have hlt : e < x := lt_of_le_of_ne (not_lt.mp h) (fun heq => hx (heq ▸ he))
        simp [tournamentOfBits, h, hlt] at hxe ⊢
        exact hxe
  -- Count bad tournaments via eFun
  let BadPair := (I_rest → Bool) × (V_out → {g : V_in → Bool // g ≠ fun _ => true})
  have hcard_bad :
      (Finset.univ.filter (fun t : PairIdx m → Bool =>
        ¬ ∃ x ∉ E, ∀ e ∈ E, (tournamentOfBits t).Adj x e)).card = Fintype.card BadPair := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨t, ht⟩ =>
          ⟨(eFun t).1, fun x => ⟨(eFun t).2 x, (hbad_iff t).1 ht x⟩⟩
        invFun := fun ⟨fRest, fCross⟩ =>
          ⟨eFun.symm (fRest, fun x => (fCross x).1),
            (hbad_iff _).2 (fun x => by simpa using (fCross x).2)⟩
        left_inv := fun ⟨t, _⟩ => by ext1; exact eFun.symm_apply_apply t
        right_inv := fun ⟨fRest, fCross⟩ => by
          ext1
          · simp
          · funext x; ext1; simp }
  have hcard_sub : Fintype.card {g : V_in → Bool // g ≠ fun _ => true} = 2 ^ n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_bool, hcard_in]
    have : Fintype.card {g : V_in → Bool // g = fun _ => true} = 1 :=
      Fintype.card_unique
    rw [this]
  have hcard_BadPair : Fintype.card BadPair = Fintype.card (I_rest → Bool) * (2 ^ n - 1) ^ (m - n) := by
    simp only [BadPair, Fintype.card_prod, Fintype.card_fun, hcard_sub, hcard_out]
  have hcard_P : Fintype.card (PairIdx m → Bool) = Fintype.card (I_rest → Bool) * (2 ^ n) ^ (m - n) := by
    rw [Fintype.card_congr eFun]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, hcard_in, hcard_out]
  rw [hcard_bad, hcard_BadPair, hcard_P]
  ring

private lemma pow_add_one_gt_two_mul (a : ℕ) (ha : 1 ≤ a) :
    2 * a ^ (a + 1) < (a + 1) ^ (a + 1) := by
  have hbin : ∀ r : ℕ, 1 ≤ r → a ^ r + r * a ^ (r - 1) ≤ (a + 1) ^ r := by
    intro r
    induction r with
    | zero => intro h; omega
    | succ r ih =>
      intro _
      rcases r with _ | r
      · simp
      · have hprev := ih (Nat.succ_pos r)
        calc
          a ^ (r + 2) + (r + 2) * a ^ (r + 1)
              ≤ (a + 1) * (a ^ (r + 1) + (r + 1) * a ^ r) := by
                have hnonneg : 0 ≤ (r + 1) * a ^ r := Nat.zero_le _
                have : (a + 1) * (a ^ (r + 1) + (r + 1) * a ^ r) =
                    a ^ (r + 2) + (r + 2) * a ^ (r + 1) + (r + 1) * a ^ r := by ring
                omega
          _ ≤ (a + 1) * (a + 1) ^ (r + 1) := Nat.mul_le_mul_left _ hprev
          _ = (a + 1) ^ (r + 2) := by ring
  have h := hbin (a + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h
  have hpos : 0 < a ^ a := Nat.pos_of_ne_zero (pow_ne_zero a (by omega))
  have hrewrite : a ^ (a + 1) + (a + 1) * a ^ a = 2 * a ^ (a + 1) + a ^ a := by ring
  omega

private lemma sq_le_pow_two (n : ℕ) : (n + 1) ^ 2 ≤ 2 ^ (2 * n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h4 : (n + 2) ^ 2 ≤ 4 * (n + 1) ^ 2 := by
      have h1 : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
      have h2 : 4 * (n + 1) ^ 2 = 4 * n ^ 2 + 8 * n + 4 := by ring
      omega
    calc
      (n + 2) ^ 2 ≤ 4 * (n + 1) ^ 2 := h4
      _ ≤ 4 * 2 ^ (2 * n) := Nat.mul_le_mul_left 4 ih
      _ = 2 ^ (2 * (n + 1)) := by ring

private lemma exists_tournament_hasPropertyS (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n := by
  classical
  let k : ℕ := 4 * (n + 1) ^ 2
  let m : ℕ := n + k * 2 ^ n
  refine ⟨m, Nat.le_add_right n _, ?_⟩
  have hmn : m - n = k * 2 ^ n := Nat.add_sub_cancel_left n _
  have hstep_pow : 2 * (2 ^ n - 1) ^ (2 ^ n) < (2 ^ n) ^ (2 ^ n) := by
    rcases n with _ | n
    · norm_num
    · have ha : 1 ≤ 2 ^ (n + 1) - 1 := by
        have : 2 ≤ 2 ^ (n + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have h := pow_add_one_gt_two_mul (2 ^ (n + 1) - 1) ha
      have heq : 2 ^ (n + 1) - 1 + 1 = 2 ^ (n + 1) := by omega
      rwa [heq] at h
  have hk_pos : 1 ≤ k := by
    dsimp [k]
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
    omega
  have hpow_k : 2 ^ k * (2 ^ n - 1) ^ (m - n) < (2 ^ n) ^ (m - n) := by
    rw [hmn]
    calc
      2 ^ k * (2 ^ n - 1) ^ (k * 2 ^ n)
          = (2 * (2 ^ n - 1) ^ (2 ^ n)) ^ k := by rw [mul_pow, ← pow_mul, mul_comm (2 ^ n) k]
      _ < ((2 ^ n) ^ (2 ^ n)) ^ k := Nat.pow_lt_pow_left hstep_pow (by omega)
      _ = (2 ^ n) ^ (k * 2 ^ n) := by rw [← pow_mul, mul_comm]
  have hchoose_lt : m.choose n < 2 ^ k := by
    have h1 : m.choose n ≤ m ^ n := by
      have hfac : n.factorial * m.choose n ≤ m ^ n := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow m n
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)) hfac
    have h2 : m ≤ 2 ^ (3 * (n + 1)) := by
      have hsq : k ≤ 2 ^ (2 * n + 2) := by
        dsimp [k]
        calc
          4 * (n + 1) ^ 2 ≤ 4 * 2 ^ (2 * n) := Nat.mul_le_mul_left 4 (sq_le_pow_two n)
          _ = 2 ^ (2 * n + 2) := by ring
      have hnle : n ≤ k * 2 ^ n := by
        have hnk : n ≤ k := by
          dsimp [k]
          have : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) (n + 1)
          omega
        calc n ≤ k := hnk
        _ = k * 1 := by ring
        _ ≤ k * 2 ^ n := Nat.mul_le_mul_left k (Nat.one_le_pow n 2 (by norm_num))
      calc
        m = n + k * 2 ^ n := rfl
        _ ≤ 2 * (k * 2 ^ n) := by omega
        _ ≤ 2 * (2 ^ (2 * n + 2) * 2 ^ n) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hsq)
        _ = 2 ^ (3 * (n + 1)) := by ring
    have h3 : m ^ n ≤ 2 ^ (3 * n * (n + 1)) := by
      calc
        m ^ n ≤ (2 ^ (3 * (n + 1))) ^ n := Nat.pow_le_pow_left h2 n
        _ = 2 ^ (3 * n * (n + 1)) := by rw [← pow_mul]; ring_nf
    have h4 : 3 * n * (n + 1) < k := by
      dsimp [k]
      have h1 : 3 * n * (n + 1) = 3 * n ^ 2 + 3 * n := by ring
      have h2 : 4 * (n + 1) ^ 2 = 4 * n ^ 2 + 8 * n + 4 := by ring
      omega
    exact lt_of_le_of_lt (h1.trans h3) (Nat.pow_lt_pow_right (by norm_num) h4)
  -- Union bound over all n-subsets E of Fin m
  let badAll : Finset (PairIdx m → Bool) :=
    (Finset.univ.filter (fun E : Finset (Fin m) => E.card = n)).biUnion (fun E =>
      Finset.univ.filter (fun t : PairIdx m → Bool =>
        ¬ ∃ x ∉ E, ∀ e ∈ E, (tournamentOfBits t).Adj x e))
  have hbadAll_mul :
      badAll.card * (2 ^ n) ^ (m - n) ≤
      m.choose n * (2 ^ n - 1) ^ (m - n) * Fintype.card (PairIdx m → Bool) := by
    calc
      badAll.card * (2 ^ n) ^ (m - n)
          ≤ (∑ E ∈ Finset.univ.filter (fun E : Finset (Fin m) => E.card = n),
              (Finset.univ.filter (fun t : PairIdx m → Bool =>
                ¬ ∃ x ∉ E, ∀ e ∈ E, (tournamentOfBits t).Adj x e)).card) * (2 ^ n) ^ (m - n) :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin m) => E.card = n),
            (Finset.univ.filter (fun t : PairIdx m → Bool =>
              ¬ ∃ x ∉ E, ∀ e ∈ E, (tournamentOfBits t).Adj x e)).card * (2 ^ n) ^ (m - n) :=
            Finset.sum_mul _ _ _
      _ = ∑ _E ∈ Finset.univ.filter (fun E : Finset (Fin m) => E.card = n),
            Fintype.card (PairIdx m → Bool) * (2 ^ n - 1) ^ (m - n) := by
            refine Finset.sum_congr rfl (fun E hE => ?_)
            exact card_bad_tournaments E (Finset.mem_filter.1 hE).2
      _ = (Finset.univ.filter (fun E : Finset (Fin m) => E.card = n)).card *
            (Fintype.card (PairIdx m → Bool) * (2 ^ n - 1) ^ (m - n)) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = m.choose n * (2 ^ n - 1) ^ (m - n) * Fintype.card (PairIdx m → Bool) := by
            have hpowset :
                (Finset.univ.filter (fun E : Finset (Fin m) => E.card = n)).card = m.choose n := by
              have hEq :
                  Finset.univ.filter (fun E : Finset (Fin m) => E.card = n) =
                  Finset.powersetCard n (Finset.univ : Finset (Fin m)) := by
                ext E
                simp [Finset.mem_powersetCard]
              rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            rw [hpowset]
            ring
  have hPpos : 0 < Fintype.card (PairIdx m → Bool) := Fintype.card_pos
  have hlt_total :
      badAll.card * (2 ^ n) ^ (m - n) < Fintype.card (PairIdx m → Bool) * (2 ^ n) ^ (m - n) := by
    have hcoeff : m.choose n * (2 ^ n - 1) ^ (m - n) < (2 ^ n) ^ (m - n) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hchoose_lt)) hpow_k
    calc
      badAll.card * (2 ^ n) ^ (m - n)
          ≤ m.choose n * (2 ^ n - 1) ^ (m - n) * Fintype.card (PairIdx m → Bool) := hbadAll_mul
      _ < (2 ^ n) ^ (m - n) * Fintype.card (PairIdx m → Bool) :=
            Nat.mul_lt_mul_of_pos_right hcoeff hPpos
      _ = Fintype.card (PairIdx m → Bool) * (2 ^ n) ^ (m - n) := mul_comm _ _
  have hbad_lt : badAll.card < (Finset.univ : Finset (PairIdx m → Bool)).card := by
    rw [Finset.card_univ]
    exact Nat.lt_of_mul_lt_mul_right hlt_total
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨tournamentOfBits t, tournamentOfBits_isTournament t, fun E hE => ?_⟩
  by_contra hno
  apply ht
  rw [Finset.mem_biUnion]
  exact ⟨E, Finset.mem_filter.2 ⟨Finset.mem_univ E, hE⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ t, hno⟩⟩

/-! ### Section 3: Paley Tournament on 19 Vertices (`f 3 ≤ 19`) -/

private def qr19 : Finset (Fin 19) := {1, 4, 5, 6, 7, 9, 11, 16, 17}

private def paley19 : Digraph (Fin 19) := ⟨fun a b => b - a ∈ qr19⟩

private lemma paley19_isTournament : paley19.IsTournament := by
  dsimp [Digraph.IsTournament, paley19]
  refine ⟨by decide, by decide⟩

private lemma paley19_key :
    ∀ b' c' : Fin 19, b' ≠ 0 → c' ≠ 0 → b' ≠ c' →
      ∃ y : Fin 19, y ≠ 0 ∧ y ≠ b' ∧ y ≠ c' ∧
        (0 - y) ∈ qr19 ∧ (b' - y) ∈ qr19 ∧ (c' - y) ∈ qr19 := by
  decide

private lemma paley19_hasPropertyS_three : HasPropertyS paley19 3 := by
  intro E hE
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hE
  have hb'0 : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hc'0 : c - a ≠ 0 := sub_ne_zero.2 hac.symm
  have hbc' : b - a ≠ c - a := fun h => hbc (sub_left_injective h)
  obtain ⟨y, hy0, hyb', hyc', h0, hb', hc'⟩ := paley19_key (b - a) (c - a) hb'0 hc'0 hbc'
  refine ⟨y + a, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => hy0 (by simpa using congr_arg (· - a) h),
      fun h => hyb' (by simpa using congr_arg (· - a) h),
      fun h => hyc' (by simpa using congr_arg (· - a) h)⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · change e - (y + e) ∈ qr19
      have : e - (y + e) = 0 - y := by abel
      rwa [this]
    · change e - (y + a) ∈ qr19
      have : e - (y + a) = (e - a) - y := by abel
      rwa [this]
    · change e - (y + a) ∈ qr19
      have : e - (y + a) = (e - a) - y := by abel
      rwa [this]

private lemma f_three_le : f 3 ≤ 19 :=
  Nat.sInf_le ⟨by norm_num, paley19, paley19_isTournament, paley19_hasPropertyS_three⟩

end SzekeresProof

/--
Szekeres and Szekeres [SzSz65] proved that $f(3)=19$ and
$$n2^n \ll f(n).$$

This is the statement for $f(3)$.
-/
theorem erdos_902.variants.szekeres_f_three : f 3 = 19 := by
  refine le_antisymm f_three_le (le_csInf ⟨19, by norm_num, paley19, paley19_isTournament,
    paley19_hasPropertyS_three⟩ ?_)
  rintro m ⟨hm, G, hG, hS⟩
  have h := szekeres_bound_of_hasPropertyS (by norm_num) hm hG hS
  norm_num at h
  exact h

/--
Szekeres and Szekeres [SzSz65] proved that $f(3)=19$ and
$$n2^n \ll f(n).$$

This is the lower bound.
-/
theorem erdos_902.variants.szekeres_lower :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * n * 2 ^ n ≤ (f n : ℝ) := by
  refine ⟨1 / 2, by norm_num, Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
  have hne : {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n}.Nonempty :=
    exists_tournament_hasPropertyS n
  obtain ⟨hnm, G, hG, hS⟩ := Nat.sInf_mem hne
  have hnat : (n + 2) * 2 ^ (n - 1) - 1 ≤ f n :=
    szekeres_bound_of_hasPropertyS hn hnm hG hS
  have hle : n * 2 ^ (n - 1) ≤ f n := by
    have hpow : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by norm_num)
    have h2 : n * 2 ^ (n - 1) ≤ (n + 2) * 2 ^ (n - 1) - 1 := by
      have : (n + 2) * 2 ^ (n - 1) = n * 2 ^ (n - 1) + 2 * 2 ^ (n - 1) := by ring
      omega
    exact h2.trans hnat
  have hreal : ((n * 2 ^ (n - 1) : ℕ) : ℝ) ≤ (f n : ℝ) := Nat.cast_le.2 hle
  have hpow_real : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rcases n with _ | k
    · omega
    · simp [pow_succ']
  push_cast at hreal
  rw [hpow_real]
  linarith

end Erdos902

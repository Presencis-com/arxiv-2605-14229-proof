module

public import Mathlib

@[expose] public section

namespace Arxiv260514229

/-- Number of pairs of marks in `A` separated by `d`. -/
def differenceCount (A : Finset ℕ) (d : ℕ) : ℕ :=
  (A.filter fun x => x + d ∈ A).card

/-- Every positive difference `d` occurs at most `d - 1` times. -/
def IsLMRuler (A : Finset ℕ) : Prop :=
  ∀ d ∈ Finset.Icc 1 (A.sup id), differenceCount A d ≤ d - 1

/-- Sum of the first `n - 1` terms of the greedy multiset `(2, 3, 3, 4, 4, 4, ...)`. -/
def gapLowerBound (n : ℕ) : ℕ :=
  (((List.range n).flatMap fun i => List.replicate (i + 1) (i + 2)).take (n - 1)).sum

end Arxiv260514229

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


namespace Arxiv260514229.Proof

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

private def blocks (m : ℕ) :=
  (List.range m).flatMap fun i => List.replicate (i + 1) (i + 2)

private theorem blocks_succ (m : ℕ) :
    blocks (m+1) = blocks m ++ List.replicate (m+1) (m+2) := by
  simp [blocks, List.range_succ, List.flatMap_append]

private theorem locate (g : ℕ) :
    ∃ m t : ℕ, m ≤ g ∧ t ≤ m ∧ g = (blocks m).length + t := by
  induction g with
  | zero => exact ⟨0, 0, le_rfl, le_rfl, rfl⟩
  | succ g ih =>
    obtain ⟨m, t, hm, ht, he⟩ := ih
    by_cases h : t < m
    · exact ⟨m, t+1, by omega, by omega, by omega⟩
    · refine ⟨m+1, 0, by omega, by omega, ?_⟩
      rw [blocks_succ, List.length_append, List.length_replicate]
      omega

private theorem blocks_extend {k n : ℕ} (h : k ≤ n) :
    ∃ l, blocks n = blocks k ++ l := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold blocks
  rw [List.range_add, List.flatMap_append]
  exact ⟨_, rfl⟩

private theorem prescribed {n m t : ℕ} (hm : m+1 ≤ n) (ht : t ≤ m) :
    ((blocks n).take ((blocks m).length + t)) = blocks m ++ List.replicate t (m+2) := by
  obtain ⟨l, e⟩ := blocks_extend hm
  rw [e, blocks_succ, List.take_append_of_le_length (by
    rw [List.length_append, List.length_replicate]
    omega)]
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
    List.take_replicate]
  simp [min_eq_left (by omega : t ≤ m+1)]

def marks : ℕ → List ℕ → Finset ℕ
  | x, [] => {x}
  | x, a :: l => insert x (marks (x+a) l)

-- Number of suffixes having a prefix of sum d. Only positive d is used.
def hits (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => (if d ∈ marks 0 (a :: l) then 1 else 0) + hits d l

private theorem start_mem (x : ℕ) (l : List ℕ) : x ∈ marks x l := by
  cases l <;> simp [marks]

private theorem mark_bounds (x : ℕ) (l : List ℕ) :
    ∀ y ∈ marks x l, x ≤ y := by
  induction l generalizing x with
  | nil => simp [marks]
  | cons a l ih =>
    intro y hy
    rw [marks, Finset.mem_insert] at hy
    rcases hy with rfl | h
    · exact le_rfl
    · exact (Nat.le_add_right _ _).trans (ih _ _ h)

private theorem marks_card (x : ℕ) (l : List ℕ) (pos : ∀ a ∈ l, 0 < a) :
    (marks x l).card = l.length + 1 := by
  induction l generalizing x with
  | nil => simp [marks]
  | cons a l ih =>
    have ha := pos a (by simp)
    have h : x ∉ marks (x+a) l := fun hx => by
      have := mark_bounds _ _ _ hx
      omega
    rw [marks, Finset.card_insert_of_notMem h, ih _ (fun b hb =>
      pos b (List.mem_cons_of_mem _ hb)), List.length_cons]

private theorem marks_sup (x : ℕ) (l : List ℕ) : (marks x l).sup id = x + l.sum := by
  induction l generalizing x with
  | nil => simp [marks]
  | cons a l ih =>
    rw [marks, Finset.sup_insert, ih, List.sum_cons, id_eq, sup_eq_right.mpr (by omega)]
    exact Nat.add_assoc _ _ _

private theorem translate (x y z : ℕ) (l : List ℕ) :
    x + z ∈ marks (x+y) l ↔ z ∈ marks y l := by
  induction l generalizing y with
  | nil => simp [marks]
  | cons a l ih =>
    simp only [marks, Finset.mem_insert, Nat.add_assoc, Nat.add_left_cancel_iff, ih]

private theorem hits_eq (d : ℕ) (hd : 0 < d) (x : ℕ) (l : List ℕ)
    (pos : ∀ a ∈ l, 0 < a) : differenceCount (marks x l) d = hits d l := by
  induction l generalizing x with
  | nil =>
    simp [differenceCount, marks, hits, Nat.ne_of_gt hd]
  | cons a l ih =>
    have ha := pos a (by simp)
    have fresh : x ∉ marks (x+a) l := fun hx => by
      have := mark_bounds _ _ _ hx
      omega
    have p : ∀ b ∈ l, 0 < b := fun b hb => pos b (List.mem_cons_of_mem _ hb)
    let A := marks (x+a) l
    have rest : (A.filter fun y => y+d ∈ insert x A) = (A.filter fun y => y+d ∈ A) := by
      ext y
      by_cases hy : y ∈ A
      · have hy' : x+a ≤ y := mark_bounds _ _ y hy
        have h : y+d ≠ x := by omega
        simp [hy, h]
      · simp [hy]
    have first : x+d ∈ insert x A ↔ d ∈ marks 0 (a :: l) := by
      simpa only [Nat.add_zero, marks, A] using translate x 0 d (a :: l)
    have hx : x ∉ A.filter (fun y => y+d ∈ A) :=
      fun h => fresh (Finset.mem_filter.mp h).1
    have tailEq : (A.filter fun y => y+d ∈ A).card = hits d l := ih (x+a) p
    change ((insert x A).filter fun y => y+d ∈ insert x A).card = _
    rw [Finset.filter_insert, rest, hits]
    by_cases h : d ∈ marks 0 (a :: l)
    · rw [ite_eq_left (first.mpr h), Finset.card_insert_of_notMem hx, tailEq,
        ite_eq_left h, Nat.add_comm]
    · rw [ite_eq_right (mt first.mp h), tailEq, ite_eq_right h, zero_add]

private theorem hits_le (d : ℕ) (l : List ℕ) : hits d l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [hits, List.length_cons]
    split <;> omega

/- The permutation is indexed from 2. The bit e removes the head. -/
def wave : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | 1, M, _ => [M]
  | r+2, M, i => M :: i :: wave r (M-1) (i+1)

def row (M e i : ℕ) := (wave (M+1-i) M i).drop e

def band (M e : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | i, n+1 => row M e i ++ band M e (i+1) n

def layout (M c u : ℕ) :=
  List.replicate u (M+1) ++ (band M 0 2 (c-1) ++ band M 1 (c+1) (M-c))

def arrangement (m t : ℕ) : List ℕ :=
  if 2*t ≤ m+1 then layout (m+1) (m+1) t else layout (m+2) (t+1) 0

private theorem wave_length (r M i : ℕ) : (wave r M i).length = r := by
  induction r using Nat.twoStepInduction generalizing M i with
  | zero => rfl
  | one => rfl
  | more r ih _ => simp only [wave, List.length_cons, ih]

private theorem row_length (M e i : ℕ) : (row M e i).length = M+1-i-e := by
  simp only [row, List.length_drop, wave_length]

private theorem wave_count (r M i a : ℕ) (h : i+r = M+1) :
    (wave r M i).count a = if i ≤ a ∧ a ≤ M then 1 else 0 := by
  induction r using Nat.twoStepInduction generalizing M i with
  | zero => rw [wave, List.count_nil, if_neg (by omega)]
  | one =>
    rw [wave, List.count_cons, List.count_nil]
    simp only [beq_iff_eq]
    split_ifs <;> omega
  | more r ih _ =>
    rw [wave, List.count_cons, List.count_cons, ih _ _ (by omega)]
    simp only [beq_iff_eq]
    split_ifs <;> omega

private theorem row_count (M e i a : ℕ) (he : e ≤ 1) (hi : i ≤ M) :
    (row M e i).count a = if i ≤ a ∧ a+e ≤ M then 1 else 0 := by
  have h := wave_count (M+1-i) M i a (by omega)
  unfold row
  interval_cases e
  · simpa using h
  · obtain ⟨l, hl⟩ : ∃ l, wave (M+1-i) M i = M :: l := by
      generalize hx : M+1-i = r
      match r with
      | 0 => omega
      | 1 => exact ⟨[], rfl⟩
      | r+2 => exact ⟨_, rfl⟩
    rw [hl, List.count_cons] at h
    rw [hl, List.drop_succ_cons, List.drop_zero]
    simp only [beq_iff_eq] at h
    split_ifs at * <;> omega

private theorem band_count (M e i n a : ℕ) (he : e ≤ 1) (hi : i+n ≤ M+1) :
    (band M e i n).count a = if a+e ≤ M then min n (a+1-i) else 0 := by
  induction n generalizing i with
  | zero => simp [band]
  | succ n ih =>
    rw [band, List.count_append, row_count _ _ _ _ he (by omega), ih _ (by omega)]
    split_ifs <;> omega

private theorem copies (n b a : ℕ) :
    (List.replicate n b).count a = if a = b then n else 0 := by
  by_cases h : a = b
  · subst b; simp
  · simp [List.count_replicate,h, Ne.symm h]

private theorem blocks_count (m a : ℕ) :
    (blocks m).count a = if a ≤ m+1 then a-1 else 0 := by
  induction m with
  | zero => simp [blocks] <;> omega
  | succ m ih =>
    rw [blocks_succ, List.count_append, copies, ih]
    split_ifs <;> omega

private theorem ordered_gaps (m t : ℕ) (ht : t ≤ m) :
    (arrangement m t).Perm (blocks m ++ List.replicate t (m+2)) := by
  apply List.perm_iff_count.mpr
  intro a
  rw [List.count_append, blocks_count, copies]
  unfold arrangement
  split <;> unfold layout <;>
    rw [List.count_append, copies, List.count_append, band_count _ _ _ _ _ (by omega) (by omega),
      band_count _ _ _ _ _ (by omega) (by omega)] <;> split_ifs <;> omega

private theorem blocks_length (m : ℕ) : 2*(blocks m).length = m*(m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [blocks_succ, List.length_append, List.length_replicate]
    nlinarith

def Capacity : Prop :=
  ∀ m t : ℕ, t ≤ m → ∀ d : ℕ, 0 < d → d ≤ (arrangement m t).length →
    hits d (arrangement m t) < d

private def pt (l : List ℕ) (n : ℕ) := (l.take n).sum

private theorem pt_full (l : List ℕ) : pt l l.length = l.sum := by simp [pt]

private theorem pt_left {l : List ℕ} (r : List ℕ) {n : ℕ} (h : n ≤ l.length) :
    pt (l ++ r) n = pt l n := by simp only [pt, List.take_append_of_le_length h]

private theorem pt_right (l r : List ℕ) (n : ℕ) :
    pt (l ++ r) (l.length+n) = l.sum + pt r n := by
  simp [pt, List.take_append, List.take_of_length_le]

private theorem pt_cons (a : ℕ) (l : List ℕ) (n : ℕ) :
    pt (a::l) (n+1) = a + pt l n := by simp only [pt,List.take_succ_cons,List.sum_cons]

private theorem pt_step (l : List ℕ) (n : ℕ) (h : n < l.length) :
    ∃ a ∈ l, pt l (n+1) = pt l n + a := by
  induction l generalizing n with
  | nil => simp at h
  | cons a l ih =>
    cases n with
    | zero => exact ⟨a, by simp, by simp [pt]⟩
    | succ n =>
      obtain ⟨b,hb,e⟩ := ih n (by simp at h; omega)
      refine ⟨b, List.mem_cons_of_mem a hb, ?_⟩
      rw [pt_cons, pt_cons, e, add_assoc]

private theorem pt_mono (l : List ℕ) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ l.length) :
    pt l s ≤ pt l t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    obtain ⟨a,_,e⟩ := pt_step l n ht
    exact (ih (by omega)).trans (by omega)

private theorem of_mark {z x : ℕ} {l : List ℕ} (h : x ∈ marks z l) :
    ∃ n ≤ l.length, x = z + pt l n := by
  induction l generalizing z with
  | nil => exact ⟨0, le_rfl, by simpa [marks, pt] using h⟩
  | cons a l ih =>
    rw [marks, Finset.mem_insert] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, by simpa [pt] using h⟩
    obtain ⟨n,hn,e⟩ := ih h
    exact ⟨n+1, Nat.succ_le_succ hn, by rw [pt_cons]; omega⟩

private theorem wave_even (r M i k : ℕ) (hr : r+i = M+1) (hk : 2*k ≤ r) :
    pt (wave r M i) (2*k) = k*(M+i) := by
  induction k generalizing r M i with
  | zero => simp [pt]
  | succ k ih =>
    obtain ⟨s,rfl⟩ : ∃ s, r = s+2 := ⟨r-2, by omega⟩
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    rw [wave, pt_cons, pt_cons]
    rw [ih _ _ _ (by omega) (by omega), show M-1+(i+1) = M+i by omega]
    ring

private theorem wave_odd (r M i k : ℕ) (hr : r+i = M+1) (hk : 2*k+1 ≤ r) :
    pt (wave r M i) (2*k+1) + k = M+k*(M+i) := by
  induction k generalizing r M i with
  | zero =>
    match r with
    | 0 => omega
    | 1 => simp [pt,wave]
    | r+2 => simp [pt,wave]
  | succ k ih =>
    obtain ⟨s,rfl⟩ : ∃ s, r = s+2 := ⟨r-2, by omega⟩
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega]
    rw [wave, pt_cons, pt_cons]
    have h := ih s (M-1) (i+1) (by omega) (by omega)
    rw [show M-1+(i+1) = M+i by omega] at h
    rw [Nat.succ_mul k (M+i)]
    omega

private def P (M i n : ℕ) := pt (wave (M+1-i) M i) n

private theorem pe {M i : ℕ} (k : ℕ) (h : i+2*k ≤ M+1) :
    P M i (2*k) = k*(M+i) := wave_even _ _ _ _ (by omega) (by omega)

private theorem po {M i : ℕ} (k : ℕ) (h : i+2*k+1 ≤ M+1) :
    P M i (2*k+1)+k = M+k*(M+i) := wave_odd _ _ _ _ (by omega) (by omega)

private theorem parity (n : ℕ) : (∃ k, n = 2*k) ∨ (∃ k, n = 2*k+1) := by
  by_cases h : n = 2*(n/2)
  · exact Or.inl ⟨_,h⟩
  · exact Or.inr ⟨n/2, by omega⟩

private theorem row_pt {M e i : ℕ} (he : e ≤ 1) (hi : i ≤ M) (n : ℕ) :
    pt (row M e i) n + e*M = P M i (n+e) := by
  unfold row P
  interval_cases e
  · simp
  generalize hx : M+1-i = r
  match r with
  | 0 => omega
  | 1 => simp [wave,pt,add_comm]
  | r+2 => simp [wave,pt,add_comm]

private theorem row_total {M e i : ℕ} (he : e ≤ 1) (hi : i ≤ M) :
    2*((row M e i).sum + e*M) = (M+1-i)*(M+i) := by
  have h := row_pt he hi (row M e i).length
  rw [pt_full, row_length, show M+1-i-e+e = M+1-i by omega] at h
  rw [h]
  rcases parity (M+1-i) with ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [hk, pe k (by omega)]; ring
  · rw [hk]
    have hp := po (M := M) (i := i) k (by omega)
    rw [add_mul, mul_assoc]
    omega

private theorem row_even {M e i : ℕ} (he : e ≤ 1) (k : ℕ) (h : i+2*k+e ≤ M+1)
    (hi : i ≤ M) : pt (row M e i) (2*k) + k*e = k*(M+i) := by
  have hp := row_pt he hi (2*k)
  interval_cases e
  · simp only [add_zero, zero_mul, mul_zero] at *
    exact hp.trans (pe k (by omega))
  · have := po (M := M) (i := i) k (by omega)
    simp only [one_mul,mul_one] at *
    omega

private theorem row_odd {M e i : ℕ} (he : e ≤ 1) (k : ℕ) (h : i+(2*k+1)+e ≤ M+1) :
    (e = 0 ∧ pt (row M e i) (2*k+1) + k = M+k*(M+i)) ∨
    (e = 1 ∧ pt (row M e i) (2*k+1) = i+k*(M+i)) := by
  have hp := row_pt he (show i ≤ M by omega) (2*k+1)
  interval_cases e
  · have := po (M := M) (i := i) k (by omega)
    simp only [add_zero, zero_mul] at hp
    exact Or.inl ⟨rfl, by omega⟩
  · rw [show 2*k+1+1 = 2*(k+1) by omega, pe _ (by omega), Nat.succ_mul k (M+i), one_mul] at hp
    exact Or.inr ⟨rfl, by omega⟩

private theorem band_mem {M e i n a : ℕ} (he : e ≤ 1) (hi : i+n ≤ M+1)
    (ha : a ∈ band M e i n) : i ≤ a ∧ a ≤ M := by
  have h := List.count_pos_iff.mpr ha
  rw [band_count _ _ _ _ _ he hi] at h
  split at h <;> omega

private theorem P_bounds {M i s : ℕ} (h : s+i ≤ M+1) :
    s*(M+i) ≤ 2*P M i s ∧ 2*P M i s + i+s ≤ s*(M+i)+M+1 := by
  rcases parity s with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [pe _ (by omega), mul_assoc]; omega
  · have := po (M := M) (i := i) k (by omega)
    rw [add_mul, mul_assoc]; omega

private def suf (M i a : ℕ) := P M i (M+1-i) - P M i (M+1-i-a)

private theorem suf_bounds {M i a : ℕ} (h : i+a ≤ M+1) :
    a*(M+i) ≤ 2*suf M i a+a ∧ 2*suf M i a ≤ a*(M+i) := by
  have h₁ := P_bounds (M := M) (i := i) (s := M+1-i) (by omega)
  have h₂ := P_bounds (M := M) (i := i) (s := M+1-i-a) (by omega)
  have h₃ : (M+1-i)*(M+i) = (M+1-i-a)*(M+i) + a*(M+i) := by
    rw [← add_mul, show M+1-i-a+a = M+1-i by omega]
  unfold suf
  omega

private theorem suf_min {M i a : ℕ} (hi : 2 ≤ i) (ha : 0 < a) (h : i+a ≤ M+1) :
    M+i ≤ 2*suf M i a + 1 := by
  have := (suf_bounds h).1
  have hh := Nat.mul_le_mul_right (M+i-1) (show 1 ≤ a by omega)
  rw [one_mul,Nat.mul_sub,mul_one] at hh
  omega

private theorem suf_eq {M i e s : ℕ} (he : e ≤ 1) (hi : i ≤ M)
    (hs : s ≤ (row M e i).length) :
    pt (row M e i) s + suf M i ((row M e i).length-s) = (row M e i).sum := by
  have hp := row_pt he hi s
  have ht := row_pt he hi (row M e i).length
  have hm := pt_mono _ hs le_rfl
  rw [pt_full] at ht hm
  simp only [row_length] at *
  rw [show M+1-i-e+e = M+1-i by omega] at ht
  unfold suf
  rw [show M+1-i-(M+1-i-e-s) = s+e by omega]
  omega

private theorem pt_range {M e i n b : ℕ} (he : e ≤ 1) (hi : i+n ≤ M+1)
    (hb : b ≤ (band M e i n).length) :
    b*i ≤ pt (band M e i n) b ∧ pt (band M e i n) b ≤ b*M := by
  induction b with
  | zero => simp [pt]
  | succ b ih =>
    obtain ⟨a,ha,eq⟩ := pt_step _ b hb
    have := band_mem he hi ha
    have := ih (by omega)
    rw [Nat.succ_mul, Nat.succ_mul]; omega

/- Sliding the starting row forward increases every prefix, strictly beyond
   length one. At a whole row the lost mass is i. The extra entry is ≥ i+2. -/
private theorem slide {M e i n b : ℕ} (he : e ≤ 1) (hi : i+n+1 ≤ M+1)
    (hb : b ≤ (band M e (i+1) n).length) :
    pt (band M e i (n+1)) b ≤ pt (band M e (i+1) n) b ∧
    (1 < b ∨ (e = 1 ∧ 0 < b) →
      pt (band M e i (n+1)) b < pt (band M e (i+1) n) b) := by
  induction n generalizing i b with
  | zero =>
    simp only [band,List.length_nil] at hb
    have : b = 0 := by omega
    simp [this,pt]
  | succ n ih =>
    have h₁ := row_length M e i
    have h₂ := row_length M e (i+1)
    by_cases small : b ≤ (row M e (i+1)).length
    · rw [band, band, pt_left _ (by omega : b ≤ (row M e i).length),
        pt_left _ small]
      rcases parity b with ⟨k,rfl⟩ | ⟨k,rfl⟩
      · have a := row_even (i := i) (M := M) he k (by omega) (by omega)
        have c := row_even (i := i+1) (M := M) he k (by omega) (by omega)
        rw [← add_assoc M i 1, Nat.mul_succ k (M+i)] at c
        omega
      · have a := row_odd (i := i) (M := M) he k (by omega)
        have c := row_odd (i := i+1) (M := M) he k (by omega)
        rw [← add_assoc M i 1, Nat.mul_succ k (M+i)] at c
        omega
    · obtain ⟨t,ht⟩ : ∃ t, b = (row M e i).length+t :=
        ⟨b-(row M e i).length,by omega⟩
      have ht' : b = (row M e (i+1)).length+(t+1) := by omega
      rw [band, List.length_append] at hb
      have hb' : t+1 ≤ (band M e (i+1+1) n).length := by omega
      have hu := (ih (i := i+1) (b := t) (by omega) (by omega)).1
      obtain ⟨a,ha,hs⟩ := pt_step _ t hb'
      have hm := band_mem he (by omega : i+1+1+n ≤ M+1) ha
      have diff : (row M e i).sum = (row M e (i+1)).sum+i := by
        have hl := row_total he (by omega : i ≤ M)
        have hr := row_total he (by omega : i+1 ≤ M)
        have h : M+1-i = (M+1-(i+1))+1 := by omega
        rw [h, Nat.succ_mul (M+1-(i+1)) (M+i)] at hl
        rw [← add_assoc M i 1, Nat.mul_succ (M+1-(i+1)) (M+i)] at hr
        omega
      have eq₁ : pt (band M e i (n+1+1)) b =
          (row M e i).sum + pt (band M e (i+1) (n+1)) t := by
        rw [band,ht,pt_right]
      have eq₂ : pt (band M e (i+1) (n+1)) b =
          (row M e (i+1)).sum + pt (band M e (i+1+1) n) (t+1) := by
        rw [band,ht',pt_right]
      omega

private def tailRows (M e C i : ℕ) := band M e i (C+1-i)

private theorem slide_many {M e C i j b : ℕ} (he : e ≤ 1) (hc : C ≤ M)
    (hij : i < j) (hj : j ≤ C+1) (hb : b ≤ (tailRows M e C j).length) :
    b ≤ (tailRows M e C i).length ∧
    pt (tailRows M e C i) b ≤ pt (tailRows M e C j) b ∧
    (1 < b ∨ (e = 1 ∧ 0 < b) →
      pt (tailRows M e C i) b < pt (tailRows M e C j) b) := by
  change i+1 ≤ j at hij
  induction j, hij using Nat.le_induction with
  | base =>
    unfold tailRows at *
    have := slide (i := i) (n := C+1-(i+1)) he (by omega) hb
    rw [show C+1-i = (C+1-(i+1))+1 by omega]
    refine ⟨?_,this⟩
    rw [band,List.length_append]; omega
  | succ j hj' ih =>
    unfold tailRows at *
    have hs := slide (i := j) (n := C+1-(j+1)) he (by omega) hb
    have ht : C+1-j = (C+1-(j+1))+1 := by omega
    have hlen : b ≤ (band M e j (C+1-j)).length := by
      rw [ht, band, List.length_append]; omega
    obtain ⟨hl,hp,_⟩ := ih (by omega) hlen
    rw [ht] at hp
    exact ⟨hl,hp.trans hs.1,fun h => lt_of_le_of_lt hp (hs.2 h)⟩

private theorem full_bounds {M c i n b : ℕ} (hi : 2 ≤ i) (hc : i+n ≤ c+1)
    (hm : c ≤ M) (hb : b ≤ (band M 0 i n).length) :
    b*(M+1) ≤ 2*pt (band M 0 i n) b ∧
    2*pt (band M 0 i n) b + c ≤ b*(M+c)+M := by
  induction n generalizing i b with
  | zero =>
    simp [band] at hb
    simp [hb,pt,hm]
  | succ n ih =>
    rw [band] at hb ⊢
    rw [List.length_append] at hb
    have ht := row_total (by decide : 0 ≤ 1) (by omega : i ≤ M)
    simp only [zero_mul, add_zero] at ht
    by_cases h : b ≤ (row M 0 i).length
    · rw [pt_left _ h]
      have hp := row_pt (by decide : 0 ≤ 1) (by omega : i ≤ M) b
      simp only [zero_mul,add_zero] at hp
      rw [hp]
      rw [row_length] at h
      have ⟨h₁,h₂⟩ := P_bounds (s := b) (M := M) (i := i) (by omega)
      by_cases h0 : b = 0
      · simp [h0,P,pt,hm]
      have hb1 : 1 ≤ b := by omega
      have hic : i ≤ c := by omega
      constructor
      · exact (Nat.mul_le_mul_left b (show M+1 ≤ M+i by omega)).trans h₁
      · nlinarith only [h₂,hb1,hic]
    · obtain ⟨t,rfl⟩ : ∃ t, b = (row M 0 i).length+t :=
        ⟨b-(row M 0 i).length,by omega⟩
      rw [pt_right]
      have ⟨h₁,h₂⟩ := ih (i := i+1) (b := t) (by omega) (by omega) (by omega)
      rw [row_length, Nat.sub_zero]
      constructor <;> nlinarith [Nat.mul_le_mul_left (M+1-i) (show i ≤ c by omega),
        Nat.mul_le_mul_left (M+1-i) (show 1 ≤ i by omega)]

private theorem short_bound {M c i n b : ℕ} (hi : c < i) (hc : i+n ≤ M+1)
    (hm : c ≤ M) (hb : b ≤ (band M 1 i n).length) :
    b*(M+c)+c ≤ 2*pt (band M 1 i n) b + M := by
  induction n generalizing i b with
  | zero =>
    simp [band] at hb
    simp [hb,pt,hm]
  | succ n ih =>
    rw [band] at hb ⊢
    rw [List.length_append] at hb
    by_cases h : b ≤ (row M 1 i).length
    · rw [pt_left _ h]
      have hp := row_pt (by decide : 1 ≤ 1) (by omega : i ≤ M) b
      rw [row_length] at h
      have ⟨h₁,_⟩ := P_bounds (s := b+1) (M := M) (i := i) (by omega)
      nlinarith only [hp,h₁,hi,Nat.mul_le_mul_left b hi.le]
    · obtain ⟨t,rfl⟩ : ∃ t, b = (row M 1 i).length+t :=
        ⟨b-(row M 1 i).length,by omega⟩
      rw [pt_right]
      have h₁ := ih (i := i+1) (b := t) (by omega) (by omega) (by omega)
      have ht := row_total (by decide : 1 ≤ 1) (by omega : i ≤ M)
      rw [row_length,show M+1-i-1 = M-i by omega]
      rw [show M+1-i = (M-i)+1 by omega] at ht
      nlinarith [Nat.mul_le_mul_left (M-i) (show c+1 ≤ i by omega),
        show M-i+i=M by omega]

/- Covers count possible starting marks. Fibres can be empty. -/
private def Fits (p : ℕ → Prop) (n : ℕ) :=
  ∃ s : Finset ℕ, s.card ≤ n ∧ ∀ x, p x → x ∈ s

private theorem Fits.weaken {p q : ℕ → Prop} {n m : ℕ} (h : Fits p n)
    (hp : ∀ x, q x → p x) (hn : n ≤ m) : Fits q m := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,hs.trans hn,fun x hx => he _ (hp _ hx)⟩

private theorem Fits.join {p q : ℕ → Prop} {n m : ℕ} (h : Fits p n)
    (k : Fits q m) : Fits (fun x => p x ∨ q x) (n+m) := by
  obtain ⟨s,hs,he⟩ := h
  obtain ⟨t,ht,hf⟩ := k
  exact ⟨s ∪ t,(Finset.card_union_le _ _).trans (Nat.add_le_add hs ht),
    fun x hx => Finset.mem_union.mpr (hx.imp (he x) (hf x))⟩

private theorem unique_fit {p : ℕ → Prop} (h : ∀ x y, p x → p y → x = y) : Fits p 1 := by
  by_cases he : ∃ x, p x
  · obtain ⟨x,hx⟩ := he
    exact ⟨{x},by simp,fun y hy => Finset.mem_singleton.mpr (h _ _ hy hx)⟩
  · exact ⟨∅,by simp,fun x hx => (he ⟨x,hx⟩).elim⟩

private theorem fit_index (p : ℕ → ℕ → Prop) (lo n : ℕ)
    (h : ∀ i, lo ≤ i → i < lo+n → ∀ x y, p i x → p i y → x = y) :
    Fits (fun x => ∃ i, lo ≤ i ∧ i < lo+n ∧ p i x) n := by
  induction n with
  | zero => exact ⟨∅,by simp,by rintro x ⟨i,hi,hj,_⟩; omega⟩
  | succ n ih =>
    have h₁ := ih (fun i a b => h i a (by omega))
    have h₂ := unique_fit (p := p (lo+n)) (h _ (by omega) (by omega))
    refine (h₁.join h₂).weaken ?_ le_rfl
    rintro x ⟨i,hi,hj,hx⟩
    by_cases e : i = lo+n
    · subst i; exact Or.inr hx
    · exact Or.inl ⟨i,hi,by omega,hx⟩

private theorem fit_rect (p : ℕ → ℕ → Prop) (lo n w : ℕ)
    (h : ∀ i, lo ≤ i → i < lo+n → Fits (p i) w) :
    Fits (fun x => ∃ i, lo ≤ i ∧ i < lo+n ∧ p i x) (n*w) := by
  induction n with
  | zero => exact ⟨∅,by simp,by rintro x ⟨i,hi,hj,_⟩; omega⟩
  | succ n ih =>
    have h₁ := ih (fun i a b => h i a (by omega))
    have h₂ := h (lo+n) (by omega) (by omega)
    rw [Nat.succ_mul]
    refine (h₁.join h₂).weaken ?_ le_rfl
    rintro x ⟨i,hi,hj,hx⟩
    by_cases e : i = lo+n
    · subst i; exact Or.inr hx
    · exact Or.inl ⟨i,hi,by omega,hx⟩

private theorem fit_tri (p : ℕ → ℕ → Prop) (lo hi : ℕ) (hl : lo ≤ hi)
    (h : ∀ i, lo ≤ i → i ≤ hi → Fits (p i) i) :
    ∃ n, 2*n+lo*lo = hi*(hi+1)+lo ∧
      Fits (fun x => ∃ i, lo ≤ i ∧ i ≤ hi ∧ p i x) n := by
  induction hi, hl using Nat.le_induction with
  | base =>
    exact ⟨lo,by ring,(h lo le_rfl le_rfl).weaken (by
      rintro x ⟨i,hi,hj,hx⟩; rwa [show i = lo by omega] at hx) le_rfl⟩
  | succ i hi ih =>
    obtain ⟨n,hn,hp⟩ := ih (fun j a b => h j a (by omega))
    refine ⟨n+(i+1), by nlinarith, ?_⟩
    refine (hp.join (h (i+1) (by omega) le_rfl)).weaken ?_ le_rfl
    rintro x ⟨j,hj,hk,hx⟩
    by_cases e : j = i+1
    · subst j; exact Or.inr hx
    · exact Or.inl ⟨j,hj,by omega,hx⟩

private def AtPos (M : ℕ) (F G : ℕ → ℕ) (i s x : ℕ) :=
  x + F i = G i + P M i s

private def EvenAt (M d : ℕ) (F G : ℕ → ℕ) (k s x : ℕ) :=
  ∃ i p : ℕ, 0 < k ∧ M < p ∧ p ≤ 2*M ∧ d = k*p ∧
    p+s+2*k ≤ 2*M+1 ∧ p + s%2 = M+i ∧ AtPos M F G i s x

private def OddAt (M d : ℕ) (F G : ℕ → ℕ) (i x : ℕ) :=
  ∃ k a s : ℕ, 2 ≤ i ∧ i ≤ a ∧ a ≤ M ∧ d = k*(M+i)+a ∧
    i+s+2*k ≤ M ∧ AtPos M F G i s x ∧
    ((∃ j, s = 2*j ∧ a+j+k = M) ∨ (∃ j, s = 2*j+1 ∧ a = i+j))

private def Inside (M d : ℕ) (F G : ℕ → ℕ) (x : ℕ) :=
  (∃ k s, EvenAt M d F G k s x) ∨ (∃ i, OddAt M d F G i x)

private theorem classify {M d i s t x : ℕ} {F G : ℕ → ℕ}
    (hi : 2 ≤ i) (hs : s < t) (ht : i+t ≤ M+1) (hx : AtPos M F G i s x)
    (h : P M i s + d = P M i t) : Inside M d F G x := by
  rcases parity s with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [pe _ (by omega)] at h
    rcases parity t with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · rw [pe _ (by omega)] at h
      refine Or.inl ⟨u-j,2*j,i,M+i,by omega,by omega,by omega,?_,by omega,by omega,hx⟩
      rw [Nat.sub_mul]; omega
    · have hu := po (M := M) (i := i) u (by omega)
      have hm := Nat.mul_le_mul_right (M+i) (show j ≤ u by omega)
      refine Or.inr ⟨i,u-j,M-u,2*j,hi,by omega,by omega,?_,by omega,hx,Or.inl ⟨j,rfl,by omega⟩⟩
      rw [Nat.sub_mul]; omega
  · have hj := po (M := M) (i := i) j (by omega)
    rcases parity t with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · rw [pe _ (by omega)] at h
      refine Or.inr ⟨i,u-(j+1),i+j,2*j+1,hi,by omega,by omega,?_,by omega,hx,Or.inr ⟨j,rfl,rfl⟩⟩
      have := Nat.mul_le_mul_right (M+i) (show j+1 ≤ u by omega)
      rw [Nat.sub_mul,Nat.succ_mul]
      rw [Nat.succ_mul] at this
      omega
    · have hu := po (M := M) (i := i) u (by omega)
      refine Or.inl ⟨u-j,2*j+1,i,M+i-1,by omega,by omega,by omega,?_,by omega,by omega,hx⟩
      rw [Nat.mul_sub,Nat.sub_mul,Nat.mul_one]; omega

private theorem even_unique {M d k s : ℕ} {F G : ℕ → ℕ} :
    ∀ x y, EvenAt M d F G k s x → EvenAt M d F G k s y → x = y := by
  rintro x y ⟨i,p,hk,_,_,hp,_,hi,hx⟩ ⟨j,q,_,_,_,hq,_,hj,hy⟩
  have : p = q := Nat.eq_of_mul_eq_mul_left hk (hp.symm.trans hq)
  have e : i = j := by omega
  subst j
  unfold AtPos at hx hy
  omega

private theorem odd_unique {M d i : ℕ} {F G : ℕ → ℕ} :
    ∀ x y, OddAt M d F G i x → OddAt M d F G i y → x = y := by
  rintro x y ⟨k,a,s,hi,ha,hA,he,hs,hx,hj⟩ ⟨l,b,t,_,hb,hB,hf,ht,hy,hu⟩
  have e : k = l := by
    rcases lt_trichotomy k l with h|h|h
    · have := Nat.mul_le_mul_right (M+i) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this; omega
    · exact h
    · have := Nat.mul_le_mul_right (M+i) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this; omega
  subst l
  have : s = t := by
    rcases hj with ⟨j,rfl,hj⟩ | ⟨j,rfl,hj⟩ <;>
      rcases hu with ⟨u,rfl,hu⟩ | ⟨u,rfl,hu⟩ <;> omega
  subst t
  unfold AtPos at hx hy
  omega

private structure Window (M d q r : ℕ) : Prop where
  big : 20 ≤ M
  low : q*(M+1) ≤ d
  high : d < (q+1)*(M+1)
  lo : r*(M+1) ≤ 2*d
  hi : 2*d < (r+1)*(M+1)
  width : r = 2*q ∨ r = 2*q+1
  room : r < M

private def ev (M q : ℕ) := (q+1)/2 * (M+1-2*q) - (if q = 3 then M/2-2 else 0)
private def od (M q : ℕ) := if q = 2 then M/2+1 else M-q-1

private theorem even_bounds {M d q r k s x : ℕ} {F G : ℕ → ℕ} (w : Window M d q r)
    (h : EvenAt M d F G k s x) :
    q < 2*k ∧ k ≤ q ∧ s+2*q ≤ M ∧
    (q = 1 → s+d < 2*M) ∧ (q = 3 → k = 2 → 2*s+5 ≤ M) := by
  obtain ⟨i,p,hk,hl,hu,hd,hs,_,_⟩ := h
  have h₁ := w.low
  have h₂ := w.high
  have h₃ : q < 2*k := by
    by_contra! hq
    nlinarith [Nat.mul_le_mul_left k hu, Nat.mul_le_mul_right M hq]
  have h₄ : k ≤ q := by
    by_contra! hq
    nlinarith [Nat.mul_le_mul (show q+1 ≤ k by omega) (show M+1 ≤ p by omega)]
  have h₅ := w.room
  have h₆ := w.width
  have h₇ : M+1+2*(q-k) ≤ p := by
    refine Nat.le_of_mul_le_mul_left ?_ hk
    have e : q-k+k = q := by omega
    nlinarith [Nat.mul_le_mul_right (q-k) (show 2*k ≤ M+1 by omega),
      congrArg (fun t => t*(M+1)) e]
  refine ⟨h₃,h₄,by omega,?_,?_⟩
  · intro hq
    rw [show k = 1 by omega, one_mul] at hd
    omega
  · intro hq hke
    subst k; subst q; omega

private theorem fit_even {M d q r : ℕ} (w : Window M d q r) (F G : ℕ → ℕ) :
    Fits (fun x => ∃ k s, EvenAt M d F G k s x) (ev M q) := by
  let p := fun k x => ∃ s, EvenAt M d F G k s x
  have general (k : ℕ) : Fits (p k) (M+1-2*q) := by
    refine (fit_index (EvenAt M d F G k) 0 (M+1-2*q) (fun _ _ _ => even_unique)).weaken ?_ le_rfl
    rintro x ⟨s,hs⟩
    have := (even_bounds w hs).2.2.1
    exact ⟨s,by omega,by omega,hs⟩
  have hm := w.big
  by_cases hq : q = 3
  · subst q
    have half : Fits (p 2) (M/2-3) := by
      refine (fit_index (EvenAt M d F G 2) 0 (M/2-3) (fun _ _ _ => even_unique)).weaken ?_ le_rfl
      rintro x ⟨s,hs⟩
      have := (even_bounds w hs).2.2.2.2 rfl rfl
      obtain ⟨i,p,hk,hl,hu,hd,hsp,hi,hx⟩ := hs
      have := w.low
      exact ⟨s,by omega,by omega,i,p,hk,hl,hu,hd,hsp,hi,hx⟩
    refine (half.join (general 3)).weaken ?_ (by simp [ev] <;> omega)
    rintro x ⟨k,s,h⟩
    obtain ⟨a,b,_⟩ := even_bounds w h
    rcases (show k = 2 ∨ k = 3 by omega) with rfl|rfl
    · exact Or.inl ⟨s,h⟩
    · exact Or.inr ⟨s,h⟩
  · unfold ev
    rw [if_neg hq,Nat.sub_zero]
    refine (fit_rect p (q/2+1) ((q+1)/2) (M+1-2*q) (fun i _ _ => general i)).weaken ?_ le_rfl
    rintro x ⟨k,s,h⟩
    obtain ⟨a,b,_⟩ := even_bounds w h
    exact ⟨k,by omega,by omega,s,h⟩

private theorem odd_bounds {M d q r i x : ℕ} {F G : ℕ → ℕ} (w : Window M d q r)
    (h : OddAt M d F G i x) :
    2 ≤ i ∧ i+q ≤ M ∧ (q = 1 → 2*i+M ≤ d) ∧
    (q = 2 → (3*i+2*M ≤ d ∨ (d ≤ 2*M+i ∧ 2*i+M ≤ d))) := by
  obtain ⟨k,a,s,hi,ha,hA,he,hs,_⟩ := h
  have h₁ := w.low
  have h₂ := w.high
  have hu : q ≤ 2*k := by
    by_contra! hq
    nlinarith [Nat.mul_le_mul_left k (show i ≤ M by omega),
      Nat.mul_le_mul_right M (show 2*k+1 ≤ q by omega)]
  have hl : 0 < q → 1 ≤ k := by omega
  refine ⟨hi,by omega,?_,?_⟩
  · intro eq
    have := hl (by omega)
    nlinarith [Nat.mul_le_mul_right (M+i) this]
  · intro eq
    by_cases hk : k = 1
    · subst k; omega
    · have : 2 ≤ k := by omega
      left; nlinarith [Nat.mul_le_mul_right (M+i) this]

private theorem fit_odd {M d q r : ℕ} (w : Window M d q r) (F G : ℕ → ℕ) :
    Fits (fun x => ∃ i, OddAt M d F G i x) (od M q) := by
  have h (l n : ℕ) := fit_index (OddAt M d F G) l n (fun _ _ _ => odd_unique)
  have hl := w.low
  have hh := w.high
  unfold od
  split
  · rename_i hq
    subst q
    refine ((h 2 ((d-2*M)/3)).join
      (h (d-2*M) ((d-M)/2+1-(d-2*M)))).weaken ?_ (by omega)
    rintro x ⟨i,hi⟩
    obtain ⟨a,_,_,b⟩ := odd_bounds w hi
    rcases b rfl with h₁ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨i,a,by omega,hi⟩
    · exact Or.inr ⟨i,by omega,by omega,hi⟩
  · refine (h 2 (M-q-1)).weaken ?_ le_rfl
    rintro x ⟨i,hi⟩
    obtain ⟨a,b,_⟩ := odd_bounds w hi
    exact ⟨i,a,by omega,hi⟩

private theorem fit_one {M d r : ℕ} (w : Window M d 1 r) (F G : ℕ → ℕ) :
    Fits (Inside M d F G) (2*M-d + ((d-M)/2-1)) := by
  have h := fit_index (EvenAt M d F G 1) 0 (2*M-d) (fun _ _ _ => even_unique)
  have g := fit_index (OddAt M d F G) 2 ((d-M)/2-1) (fun _ _ _ => odd_unique)
  refine (h.join g).weaken ?_ le_rfl
  rintro x (⟨k,s,hx⟩|⟨i,hx⟩)
  · obtain ⟨a,b,_,c,_⟩ := even_bounds w hx
    have e : k = 1 := by omega
    subst k
    have := c rfl
    exact Or.inl ⟨s,by omega,by omega,hx⟩
  · obtain ⟨a,_,c,_⟩ := odd_bounds w hx
    have := c rfl
    exact Or.inr ⟨i,a,by omega,hx⟩

private def side (c e i C M : ℕ) :=
  (e = 0 ∧ i ≤ c ∧ C = c) ∨ (e = 1 ∧ c < i ∧ C = M)

private def pref (M e C i b : ℕ) := pt (tailRows M e C (i+1)) b

/- An intact row with a one-gap continuation can tie with its neighbour.
   The extra slot j in that column separates the two parities. -/
private def slot (e a b i : ℕ) := if e = 0 ∧ b = 1 then a + i%2 else a

private def Cross (M c d : ℕ) (G : ℕ → ℕ) (j v x : ℕ) :=
  ∃ e C i a b : ℕ, side c e i C M ∧ 2 ≤ i ∧ i ≤ C ∧ 0 < a ∧ i+a ≤ M+1 ∧
    0 < b ∧ b ≤ (tailRows M e C (i+1)).length ∧
    d = suf M i a + pref M e C i b ∧ x+d+(tailRows M e C (i+1)).sum = G i + pref M e C i b ∧
    j+e = a+b ∧ v = slot e a b i

private theorem cross_order {M e C i i' a b d : ℕ}
    (he : e ≤ 1) (hc : C ≤ M) (hi : i' ≤ C) (h : i < i')
    (ha : 0 < a) (hr : i'+a ≤ M+1) (hb : 0 < b)
    (hl : b ≤ (tailRows M e C (i'+1)).length)
    (hd : d = suf M i a + pref M e C i b)
    (hd' : d = suf M i' a + pref M e C i' b)
    (hv : slot e a b i = slot e a b i') : False := by
  have ⟨_,h₁,h₂⟩ := slide_many (i := i+1) (j := i'+1) he hc (by omega) (by omega) hl
  have h₃ := (suf_bounds (M := M) (i := i) (a := a) (by omega)).2
  have h₄ := (suf_bounds hr).1
  have h₅ := Nat.mul_le_mul_left a (show M+i+1 ≤ M+i' by omega)
  rw [Nat.mul_succ] at h₅
  unfold pref at *
  by_cases h' : 1 < b ∨ e = 1 ∧ 0 < b
  · have := h₂ h'; omega
  · have hi' : i+2 ≤ i' := by unfold slot at hv; split at hv <;> omega
    have h₆ := Nat.mul_le_mul_left a (show M+i+2 ≤ M+i' by omega)
    rw [Nat.mul_add, Nat.mul_two] at h₆
    omega

private theorem separate {M c i i' a b a' b' d : ℕ}
    (hm : c ≤ M) (hc : M+2 ≤ 2*c)
    (hi : 2 ≤ i) (hio : i ≤ c) (hio' : c < i') (hi' : i' ≤ M)
    (ha : 0 < a) (hr : i+a ≤ M+1) (hr' : i'+a' ≤ M+1)
    (hl : b ≤ (tailRows M 0 c (i+1)).length)
    (hl' : b' ≤ (tailRows M 1 M (i'+1)).length)
    (hd : d = suf M i a + pref M 0 c i b)
    (hd' : d = suf M i' a' + pref M 1 M i' b')
    (hj : a+b+1 = a'+b') : False := by
  unfold pref tailRows at *
  have hu := (full_bounds (i := i+1) (by omega) (by omega) hm hl).2
  have hv := short_bound (c := c) (i := i'+1) (by omega) (by omega) hm hl'
  have hf := (suf_bounds hr).2
  have hg := (suf_bounds hr').1
  have h₁ := Nat.mul_le_mul_left a (show M+i ≤ M+c by omega)
  have h₂ := Nat.mul_le_mul_left a' (show M+c+1 ≤ M+i' by omega)
  have h₃ : (a+b+1)*(M+c) = (a'+b')*(M+c) := congrArg (fun u => u*(M+c)) hj
  rw [Nat.mul_succ] at h₂
  rw [Nat.succ_mul,add_mul,add_mul] at h₃
  omega

private theorem cross_unique {M c d j v : ℕ} (hm : c ≤ M) (hc : M+2 ≤ 2*c) (G : ℕ → ℕ) :
    ∀ x y, Cross M c d G j v x → Cross M c d G j v y → x = y := by
  rintro x y ⟨e,C,i,a,b,hs,hi,hC,ha,hr,hb,hl,hd,hx,hj,hv⟩
    ⟨f,D,t,u,w,hs',ht,hD,hu,hr',hw,hl',hd',hy,hj',hv'⟩
  have hsame : e = f ∧ C = D := by
    rcases hs with ⟨rfl,hio,rfl⟩ | ⟨rfl,hio,rfl⟩ <;>
      rcases hs' with ⟨rfl,hio',rfl⟩ | ⟨rfl,hio',rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact (separate hm hc hi hio hio' hD ha hr hr' hl hl' hd hd' (by omega)).elim
    · exact (separate hm hc ht hio' hio hC hu hr' hr hl' hl hd' hd (by omega)).elim
    · exact ⟨rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := hsame
  have he : e ≤ 1 := by unfold side at hs; omega
  have hcm : C ≤ M := by unfold side at hs; omega
  have hslot := hv.symm.trans hv'
  have hpair : a = u ∧ b = w := by
    unfold slot at hslot
    split_ifs at hslot <;> omega
  obtain ⟨rfl,rfl⟩ := hpair
  rcases lt_trichotomy i t with h|h|h
  · exact (cross_order he hcm hD h ha hr' hb hl' hd hd' hslot).elim
  · subst t; omega
  · exact (cross_order he hcm hC h ha hr hb hl hd' hd hslot.symm).elim

private theorem cross_range {M d q r c j v x : ℕ} {G : ℕ → ℕ} (w : Window M d q r)
    (hm : c ≤ M) (hc : M+2 ≤ 2*c) (h : Cross M c d G j v x) :
    q ≤ j ∧ j ≤ r ∧ 1 ≤ v ∧ v ≤ j ∧ M+4 ≤ d := by
  obtain ⟨e,C,i,a,b,hs,hi,hC,ha,hr,hb,hl,hd,hx,hj,hv⟩ := h
  have he : e ≤ 1 := by unfold side at hs; omega
  have ht : C ≤ M := by unfold side at hs; omega
  have h₁ := suf_bounds hr
  have h₂ := pt_range (i := i+1) he (by omega : i+1+(C+1-(i+1)) ≤ M+1) hl
  have big := w.big
  have hu : d ≤ (a+b)*M := by
    unfold pref tailRows at hd
    nlinarith only [hd,h₁.2,h₂.2,Nat.mul_le_mul_left a (show i ≤ M by omega)]
  have hlower : (a+b)*(M+1) ≤ 2*d ∧ M+4 ≤ d := by
    unfold pref tailRows at hd
    have hsum : a*(M+1) ≤ 2*suf M i a := by
      nlinarith only [h₁.1,Nat.mul_le_mul_left a hi]
    rcases hs with ⟨rfl,hio,hside⟩ | ⟨rfl,hio,hside⟩ <;> subst C
    · have hp := (full_bounds (i := i+1) (by omega) (by omega) hm hl).1
      constructor
      · nlinarith only [hd,hsum,hp]
      by_cases h3 : 3 ≤ a+b
      · nlinarith only [hd,hsum,hp,big,Nat.mul_le_mul_right (M+1) h3]
      have h : b = 1 := by omega
      subst b
      have hone : pt (band M 0 (i+1) (c+1-(i+1))) 1 = M := by
        have hit : i < c := by
          by_contra! h
          unfold tailRows at hl
          rw [show c+1-(i+1) = 0 by omega,band,List.length_nil] at hl
          omega
        rw [show c+1-(i+1) = (c-i-1)+1 by omega,band,
          pt_left _ (by rw [row_length]; omega : 1 ≤ (row M 0 (i+1)).length)]
        have := row_odd (M := M) (i := i+1) (by decide : 0 ≤ 1) 0 (by omega)
        simpa using this
      rw [hone] at hd
      have := suf_min hi ha hr
      omega
    · have hf : b*(i+1) ≤ pt (band M 1 (i+1) (M+1-(i+1))) b := h₂.1
      constructor
      · nlinarith only [hf,hd,hsum,Nat.mul_le_mul_left b (show M+1 ≤ 2*(i+1) by omega)]
      · have := suf_min hi ha hr
        have := Nat.mul_le_mul_right (i+1) (show 1 ≤ b by omega)
        omega
  have low := w.low
  have high := w.hi
  have hq : q < a+b := by
    by_contra! h'
    nlinarith only [ha,hb,hu,low,Nat.mul_le_mul_right (M+1) h']
  have hk : a+b ≤ r := by
    by_contra! h'
    nlinarith only [hlower.1,high,Nat.mul_le_mul_right (M+1) (show r+1 ≤ a+b by omega)]
  unfold slot at hv
  split at hv <;> omega

private theorem fit_cross {M d q r c : ℕ} (w : Window M d q r)
    (hm : c ≤ M) (hc : M+2 ≤ 2*c) (G : ℕ → ℕ) :
    ∃ n, 2*n+q*q = r*(r+1)+q ∧ Fits (fun x => ∃ j v, Cross M c d G j v x) n := by
  let p := fun j x => ∃ v, 1 ≤ v ∧ v < 1+j ∧ Cross M c d G j v x
  have hw := w.width
  obtain ⟨n,hn,h⟩ := fit_tri p q r (by omega) (fun j _ _ =>
    fit_index (Cross M c d G j) 1 j (fun _ _ _ => cross_unique hm hc G))
  refine ⟨n,hn,h.weaken ?_ le_rfl⟩
  rintro x ⟨j,v,hx⟩
  obtain ⟨a,b,hv,hj,_⟩ := cross_range w hm hc hx
  exact ⟨j,a,b,v,hv,by omega,hx⟩

private def Path (z : ℕ) (l : List ℕ) (d x : ℕ) :=
  ∃ s t : ℕ, s < t ∧ t ≤ l.length ∧ x = z + pt l s ∧ x+d = z + pt l t

private theorem cut {z d x : ℕ} {l k : List ℕ} (h : Path z (l ++ k) d x) :
    Path z l d x ∨ Path (z+l.sum) k d x ∨
      ∃ s b, s < l.length ∧ 0 < b ∧ b ≤ k.length ∧
        x = z + pt l s ∧ x+d = z+l.sum+pt k b := by
  obtain ⟨s,t,hst,ht,hx,hy⟩ := h
  rw [List.length_append] at ht
  by_cases h₁ : t ≤ l.length
  · rw [pt_left _ (by omega : s ≤ l.length)] at hx
    rw [pt_left _ h₁] at hy
    exact Or.inl ⟨s,t,hst,h₁,hx,hy⟩
  right
  rw [show t = l.length+(t-l.length) by omega,pt_right,← add_assoc] at hy
  by_cases h₂ : s < l.length
  · rw [pt_left _ h₂.le] at hx
    exact Or.inr ⟨s,t-l.length,h₂,by omega,by omega,hx,hy⟩
  · rw [show s = l.length+(s-l.length) by omega,pt_right,← add_assoc] at hx
    exact Or.inl ⟨s-l.length,t-l.length,by omega,by omega,hx,hy⟩

private def Classified (M c d : ℕ) (F G : ℕ → ℕ) (x : ℕ) :=
  Inside M d F G x ∨ ∃ j v, Cross M c d G j v x

private theorem classify_band {M c d e i n z x : ℕ} {F G : ℕ → ℕ}
    (hc : c ≤ M) (hi : 2 ≤ i) (hlim : i+n ≤ M+1)
    (hs : ∀ j, i ≤ j → j < i+n → side c e j (i+n-1) M ∧
      F j = (tailRows M e (i+n-1) j).sum + e*M ∧ G j = z+(band M e i n).sum)
    (h : Path z (band M e i n) d x) : Classified M c d F G x := by
  induction n generalizing i z with
  | zero => obtain ⟨s,t,a,b,_⟩ := h; simp [band] at b; omega
  | succ n ih =>
    have ⟨hside,hf,hg⟩ := hs i le_rfl (by omega)
    have he : e ≤ 1 := by unfold side at hside; omega
    let C := i+(n+1)-1
    have ht : tailRows M e C (i+1) = band M e (i+1) n := by
      unfold tailRows; rw [show C+1-(i+1) = n by unfold C; omega]
    have hT : tailRows M e C i = row M e i ++ band M e (i+1) n := by
      unfold tailRows; rw [show C+1-i = n+1 by unfold C; omega,band]
    rw [hT,List.sum_append] at hf
    rw [band,List.sum_append] at hg
    rw [band] at h
    rcases cut h with h | h | ⟨s,b,hsl,hb,hbl,hx,hy⟩
    · obtain ⟨s,t,hst,htl,hx,hy⟩ := h
      have hp := row_pt he (by omega : i ≤ M) s
      have hp' := row_pt he (by omega : i ≤ M) t
      rw [row_length] at htl
      left
      exact classify (s := s+e) (t := t+e) hi (by omega) (by omega)
        (by unfold AtPos; omega) (by omega)
    · refine ih (i := i+1) (z := z+(row M e i).sum) (by omega) (by omega) ?_ h
      intro j h₁ h₂
      obtain ⟨ha,hb,hd⟩ := hs j (by omega) (by omega)
      rw [show i+1+n = i+(n+1) by omega]
      rw [band,List.sum_append] at hd
      exact ⟨ha,hb,by omega⟩
    · let a := (row M e i).length-s
      have hsu := suf_eq he (by omega : i ≤ M) hsl.le
      have hlen := row_length M e i
      right
      refine ⟨a+b-e,slot e a b i,e,C,i,a,b,hside,hi,by unfold C; omega,
        by unfold a; omega,by unfold a; omega,hb,by rw [ht]; exact hbl,?_,?_,by omega,rfl⟩
      · unfold pref; rw [ht]; unfold a; omega
      · unfold pref; rw [ht]; omega

private theorem last_full {M i n s : ℕ} (hi : 2 ≤ i) (hc : i+n ≤ M+1)
    (h : s < (band M 0 i n).length) :
    2*pt (band M 0 i n) s + M + (i+n-1) ≤ 2*(band M 0 i n).sum + 1 := by
  induction n generalizing i s with
  | zero => simp [band] at h
  | succ n ih =>
    rw [band,List.length_append] at h
    rw [band,List.sum_append]
    by_cases hs : s < (row M 0 i).length
    · rw [pt_left _ hs.le]
      have hm := pt_mono _ hs.le le_rfl
      rw [pt_full] at hm
      cases n with
      | zero =>
        have he := suf_eq (by decide : 0 ≤ 1) (by omega : i ≤ M) hs.le
        have hl := row_length M 0 i
        have hf := suf_min hi (show 0 < (row M 0 i).length-s by omega)
          (by omega : i+((row M 0 i).length-s) ≤ M+1)
        omega
      | succ n =>
        have ht := ih (i := i+1) (s := 0) (by omega) (by omega) (by
          rw [band,List.length_append,row_length]; omega)
        omega
    · obtain ⟨b,rfl⟩ : ∃ b, s = (row M 0 i).length + b :=
        ⟨s-(row M 0 i).length, by omega⟩
      rw [pt_right]
      have := ih (i := i+1) (s := b) (by omega) (by omega) (by omega)
      omega

private def Junction (M d r z : ℕ) (l : List ℕ) (x : ℕ) :=
  M+4 ≤ d ∧ ∃ b, 1 ≤ b ∧ b < r ∧ x+d = z+pt l b

private theorem fit_junction (M d r z : ℕ) (l : List ℕ) :
    Fits (Junction M d r z l) (r-1) := by
  refine (fit_index (fun b x => x+d = z+pt l b) 1 (r-1) (by
    intro b _ _ x y hx hy; omega)).weaken ?_ le_rfl
  rintro x ⟨_,b,hb,hr,hx⟩
  exact ⟨b,hb,by omega,hx⟩

private theorem junction_lt {M d q r b : ℕ} (w : Window M d q r)
    (h : M+1+b*(M+1) ≤ 2*d) : b < r := by
  have := w.hi
  by_contra! h'
  nlinarith only [h,this,Nat.mul_le_mul_right (M+1) h']

private theorem pt_copies (u a s : ℕ) (h : s ≤ u) :
    pt (List.replicate u a) s = s*a := by
  simp [pt,List.take_replicate,min_eq_left h,min_eq_right h,List.sum_replicate,smul_eq_mul]

private theorem classify_layout {M c u d q r : ℕ} (w : Window M d q r)
    (hm : c ≤ M) (hc : M+2 ≤ 2*c) (hu : 2*u ≤ M) (hcase : c = M ∨ u = 0) :
    ∃ F G : ℕ → ℕ, ∃ z l, ∀ x, Path 0 (layout M c u) d x →
      Classified M c d F G x ∨ Junction M d r z l x := by
  let L := band M 0 2 (c-1)
  let R := band M 1 (c+1) (M-c)
  let U := List.replicate u (M+1)
  let F := fun j => if j = 1 then 0 else if j ≤ c then (tailRows M 0 c j).sum
    else (tailRows M 1 M j).sum + M
  let G := fun j => if j = 1 then 0 else if j ≤ c then U.sum + L.sum
    else U.sum + L.sum + R.sum
  have big := w.big
  have hL : ∀ x, Path U.sum L d x → Classified M c d F G x := by
    intro x h
    refine classify_band (e := 0) (n := c-1) hm (by decide : 2 ≤ 2) (by omega) ?_ h
    intro j hj hj'
    rw [show 2+(c-1)-1 = c by omega]
    exact ⟨Or.inl ⟨rfl,by omega,rfl⟩,by simp [F,show j ≠ 1 by omega,show j ≤ c by omega],
      by simp [G,L,show j ≠ 1 by omega,show j ≤ c by omega]⟩
  have hR : ∀ x, Path (U.sum+L.sum) R d x → Classified M c d F G x := by
    intro x h
    refine classify_band (e := 1) (n := M-c) hm (by omega : 2 ≤ c+1) (by omega) ?_ h
    intro j hj hj'
    rw [show c+1+(M-c)-1 = M by omega]
    exact ⟨Or.inr ⟨rfl,by omega,rfl⟩,by simp [F,show j ≠ 1 by omega,show ¬j ≤ c by omega],
      by simp [G,R,show j ≠ 1 by omega,show ¬j ≤ c by omega]⟩
  rcases hcase with hcase|hcase
  · refine ⟨F,G,U.sum,L,?_⟩
    intro x h
    change Path 0 (U ++ (L ++ R)) d x at h
    have hr : R = [] := by simp [R,hcase,band]
    rw [hr,List.append_nil] at h
    rcases cut h with ⟨s,t,hst,ht,hx,hy⟩ | h | ⟨s,b,hs,hb,hbl,hx,hy⟩
    · have hl : U.length = u := by simp [U]
      have hp : pt U s = s*(M+1) := pt_copies _ _ _ (by omega)
      have ht' : pt U t = t*(M+1) := pt_copies _ _ _ (by omega)
      left; left; left
      refine ⟨t-s,2*s,1,M+1,by omega,by omega,by omega,?_,by omega,by omega,?_⟩
      · rw [Nat.sub_mul]; omega
      · unfold AtPos
        rw [pe _ (by omega)]
        simpa [G,F,hp] using hx
    · rw [zero_add] at h; exact Or.inl (hL x h)
    · have hl : U.length = u := by simp [U]
      have hp : pt U s = s*(M+1) := pt_copies _ _ _ (by omega)
      have ht' : U.sum = u*(M+1) := by rw [← pt_full,hl]; exact pt_copies _ _ _ le_rfl
      have hg := (full_bounds (c := c) (i := 2) (by omega) (by omega) hm hbl).1
      change b*(M+1) ≤ 2*pt L b at hg
      have hh := Nat.mul_le_mul_right (M+1) (show s+1 ≤ u by omega)
      rw [Nat.succ_mul] at hh
      have hb1 := Nat.mul_le_mul_right (M+1) (show 1 ≤ b by omega)
      exact Or.inr ⟨by omega, b,hb,junction_lt w (by omega),by omega⟩
  · refine ⟨F,G,U.sum+L.sum,R,?_⟩
    intro x h
    change Path 0 (U ++ (L ++ R)) d x at h
    have hnil : U = [] := by simp [U,hcase]
    have hzero : U.sum = 0 := by simp [hnil]
    rw [hnil,List.nil_append,← hzero] at h
    rcases cut h with h|h|⟨s,b,hs,hb,hbl,hx,hy⟩
    · exact Or.inl (hL x h)
    · exact Or.inl (hR x h)
    · have hf := last_full (i := 2) (n := c-1) (by omega) (by omega : 2+(c-1) ≤ M+1) hs
      change 2*pt L s + M + (2+(c-1)-1) ≤ 2*L.sum + 1 at hf
      have hp := (pt_range (M := M) (i := c+1) (n := M-c)
        (by decide : 1 ≤ 1) (by omega) hbl).1
      change b*(c+1) ≤ pt R b at hp
      have hb1 := Nat.mul_le_mul_right (c+1) (show 1 ≤ b by omega)
      have hf' : 2*pt L s + M+1 ≤ 2*L.sum := by omega
      have hp' : b*(M+1) ≤ 2*pt R b := by
        nlinarith only [hp,Nat.mul_le_mul_left b (show M+1 ≤ 2*(c+1) by omega)]
      exact Or.inr ⟨by omega, b,hb,junction_lt w (by omega),hy⟩

private theorem estimate {M d q r n : ℕ} (w : Window M d q r)
    (hn : 2*n+q*q = r*(r+1)+q) (hq : 2 ≤ q) :
    ev M q + od M q + n + (r-1) < d := by
  have hm := w.big
  have hroom := w.room
  have lo := w.lo
  have width := w.width
  by_cases h : q ≤ 8
  · interval_cases q <;> rcases width with rfl|rfl <;> norm_num [ev,od] at * <;> omega
  unfold ev od
  rw [if_neg (by omega : q ≠ 3),Nat.sub_zero,if_neg (by omega : q ≠ 2)]
  have h₁ : 2*((q+1)/2)*(M+1-2*q) ≤ (q+1)*(M+1-2*q) :=
    Nat.mul_le_mul_right _ (by omega)
  have h₂ : M+1-2*q+2*q = M+1 := by omega
  have h₃ : (q+1)*(M+1-2*q+2*q) = (q+1)*(M+1) := congrArg (fun a => (q+1)*a) h₂
  have h₄ : M-q-1+q+1 = M := by omega
  have h₅ : r-1+1 = r := by omega
  rcases width with rfl|rfl
  · nlinarith [Nat.mul_le_mul_right (M-(2*q+1)) (show 3 ≤ q by omega),
      Nat.mul_le_mul_right q (show 9 ≤ q by omega),
      congrArg (fun t => q*t) (show M-(2*q+1)+(2*q+1)=M by omega),
      show M-(2*q+1)+(2*q+1)=M by omega]
  · nlinarith [Nat.mul_le_mul_right (M-(2*q+2)) (show 2 ≤ q by omega),
      Nat.mul_le_mul_right q (show 9 ≤ q by omega),
      congrArg (fun t => q*t) (show M-(2*q+2)+(2*q+2)=M by omega),
      show M-(2*q+2)+(2*q+2)=M by omega]

private theorem path_fit {M d q r c u : ℕ} (w : Window M d q r)
    (hm : c ≤ M) (hc : M+2 ≤ 2*c) (hu : 2*u ≤ M) (hcase : c = M ∨ u = 0)
    (hd : 0 < d) : Fits (Path 0 (layout M c u) d) (d-1) := by
  obtain ⟨F,G,z,l,h⟩ := classify_layout w hm hc hu hcase
  have hl := w.low
  have hh := w.high
  have hw := w.width
  have hr := w.lo
  have hb := w.big
  have small (hs : d < M+4) : ∀ x, Path 0 (layout M c u) d x → Inside M d F G x := by
    intro x hx
    rcases h x hx with (hi | ⟨j,v,hj⟩) | ⟨hj,_⟩
    · exact hi
    · have := (cross_range w hm hc hj).2.2.2.2; omega
    · omega
  by_cases hq : q = 0
  · subst q
    have hfit := fit_index (OddAt M d F G) 2 (d-1) (fun _ _ _ => odd_unique)
    refine hfit.weaken ?_ le_rfl
    intro x hx
    rcases small (by omega) x hx with ⟨k,s,he⟩|⟨i,hi⟩
    · obtain ⟨a,b,_⟩ := even_bounds w he; omega
    · refine ⟨i,?_,?_,hi⟩ <;> obtain ⟨k,a,s,hil,ha,hA,he,_⟩ := hi <;> omega
  obtain ⟨n,hn,hnc⟩ := fit_cross w hm hc G
  have hj := fit_junction M d r z l
  by_cases h₁ : q = 1
  · subst q
    have hf := fit_one w F G
    by_cases hs : d < M+4
    · exact hf.weaken (small hs) (by omega)
    apply ((hf.join hnc).join hj).weaken h
    rcases hw with rfl | rfl <;> omega
  · have hf := (fit_even w F G).join (fit_odd w F G)
    have := estimate w hn (by omega)
    exact ((hf.join hnc).join hj).weaken h (by omega)

private theorem big_layout {M c u d : ℕ} (hM : 20 ≤ M) (hm : c ≤ M) (hc : M+2 ≤ 2*c)
    (hu : 2*u ≤ M) (hcase : c = M ∨ u = 0) (hd : 0 < d) (hsize : 2*d ≤ M*M)
    (pos : ∀ a ∈ layout M c u, 0 < a) : hits d (layout M c u) < d := by
  let q := d / (M+1)
  let r := 2*d / (M+1)
  have hlo : q*(M+1) ≤ d := Nat.div_mul_le_self _ _
  have hhi : d < (q+1)*(M+1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < M+1)).mp (Nat.lt_succ_self _)
  have hro : r*(M+1) ≤ 2*d := Nat.div_mul_le_self _ _
  have hri : 2*d < (r+1)*(M+1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < M+1)).mp (Nat.lt_succ_self _)
  have hq : 2*q ≤ r := by
    by_contra! ha
    nlinarith only [hlo,hri,Nat.mul_le_mul_right (M+1) (show r+1 ≤ 2*q by omega)]
  have hr : r ≤ 2*q+1 := by
    by_contra! ha
    nlinarith only [hhi,hro,Nat.mul_le_mul_right (M+1) (show 2*q+2 ≤ r by omega)]
  have hroom : r < M := by
    by_contra! ha
    nlinarith only [hM,hsize,hro,Nat.mul_le_mul_right (M+1) ha]
  have w : Window M d q r := ⟨hM,hlo,hhi,hro,hri,by omega,hroom⟩
  obtain ⟨s,hs,hmem⟩ := path_fit w hm hc hu hcase hd
  rw [← hits_eq _ hd 0 _ pos,differenceCount]
  refine lt_of_le_of_lt (Finset.card_le_card ?_) (lt_of_le_of_lt hs (by omega))
  intro x hx
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
  obtain ⟨i,hi,he⟩ := of_mark h₁
  obtain ⟨j,hj,hf⟩ := of_mark h₂
  have hlt : i < j := by
    by_contra! h
    have := pt_mono _ h hi
    omega
  exact hmem x ⟨i,j,hlt,hj,he,hf⟩

/- Binary sets for the small cases. Only the forward membership implication
   is needed. Clear one low bit per step, stopping at zero. -/
private def bitsFrom : ℕ → List ℕ → ℕ
  | z, [] => 2^z
  | z, a::l => 2^z ||| bitsFrom (z+a) l

private theorem bit_mem {z i : ℕ} {l : List ℕ} (hi : i ∈ marks z l) :
    (bitsFrom z l).testBit i = true := by
  induction l generalizing z with
  | nil =>
    simp only [marks, Finset.mem_singleton] at hi
    simp [bitsFrom,Nat.testBit_two_pow,hi]
  | cons a l ih =>
    rw [marks,Finset.mem_insert] at hi
    rw [bitsFrom,Nat.testBit_or,Bool.or_eq_true]
    rcases hi with rfl|h
    · left; simp [Nat.testBit_two_pow]
    · exact Or.inr (ih h)

private theorem half_bit (x i : ℕ) : x.testBit (i+1) = (x/2).testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,
    pow_succ, Nat.div_div_eq_div_mul,mul_comm (2^i)]

private theorem keep_high {i j x : ℕ} (h : i < j) (hi : x.testBit i = true) :
    (x-1).testBit j = x.testBit j := by
  induction j generalizing i x with
  | zero => omega
  | succ j ih =>
    rw [half_bit,half_bit]
    by_cases he : (x-1)/2 = x/2
    · rw [he]
    cases i with
    | zero =>
      rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,pow_zero,Nat.div_one] at hi
      omega
    | succ i =>
      rw [half_bit] at hi
      rw [show (x-1)/2 = x/2-1 by omega]
      exact ih (by omega : i < j) hi

private def sparse : ℕ → ℕ → Bool
  | 0, x => x == 0
  | k+1, x => if x == 0 then true else sparse k (x &&& (x-1))

private theorem sparse_bound (s : Finset ℕ) (k x : ℕ)
    (h : sparse k x = true) (hm : ∀ i ∈ s, x.testBit i = true) : s.card ≤ k := by
  induction k generalizing x s with
  | zero =>
    simp [sparse] at h
    subst x
    have : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro i hi; have := hm i hi; simp at this)
    simp [this]
  | succ k ih =>
    by_cases hs : s.Nonempty
    · let i := s.min' hs
      have hi : i ∈ s := s.min'_mem hs
      have hx : x ≠ 0 := by intro e; have := hm i hi; simp [e] at this
      simp [sparse,hx] at h
      have hb := ih (s.erase i) _ h (by
        intro j hj
        obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
        have hlt : i < j := lt_of_le_of_ne (s.min'_le _ hj) (Ne.symm hne)
        rw [Nat.testBit_and,keep_high hlt (hm _ hi),hm _ hj] <;> rfl)
      rw [Finset.card_erase_of_mem hi] at hb
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp

private def upto (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && upto f n

private theorem upto_ok {f : ℕ → Bool} {n : ℕ} (h : upto f n = true)
    (i : ℕ) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
    · exact h.1
    · exact ih h.2 h'

private def checkList (l : List ℕ) : Bool :=
  let x := bitsFrom 0 l
  upto (fun i => sparse i (x &&& (x >>> (i+1)))) l.length

private theorem check_sound {l : List ℕ} (h : checkList l = true)
    (pos : ∀ a ∈ l, 0 < a) {d : ℕ} (hd : 0 < d) (hl : d ≤ l.length) :
    hits d l < d := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1, by omega⟩
  rw [← hits_eq _ hd 0 _ pos,differenceCount]
  unfold checkList at h
  have hk := upto_ok h k hl
  apply Nat.lt_succ_of_le
  refine sparse_bound _ _ _ hk ?_
  intro i hi
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hi
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true]
  exact ⟨bit_mem ha,by simpa only [add_comm] using bit_mem hb⟩

private def checkRow (m : ℕ) := upto (fun t => checkList (arrangement m t)) (m+1)

private theorem checkRow_0 : checkRow 0 = true := by decide +kernel
private theorem checkRow_1 : checkRow 1 = true := by decide +kernel
private theorem checkRow_2 : checkRow 2 = true := by decide +kernel
private theorem checkRow_3 : checkRow 3 = true := by decide +kernel
private theorem checkRow_4 : checkRow 4 = true := by decide +kernel
private theorem checkRow_5 : checkRow 5 = true := by decide +kernel
private theorem checkRow_6 : checkRow 6 = true := by decide +kernel
private theorem checkRow_7 : checkRow 7 = true := by decide +kernel
private theorem checkRow_8 : checkRow 8 = true := by decide +kernel
private theorem checkRow_9 : checkRow 9 = true := by decide +kernel
private theorem checkRow_10 : checkRow 10 = true := by decide +kernel
private theorem checkRow_11 : checkRow 11 = true := by decide +kernel
private theorem checkRow_12 : checkRow 12 = true := by decide +kernel
private theorem checkRow_13 : checkRow 13 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem checkRow_14 : checkRow 14 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem checkRow_15 : checkRow 15 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem checkRow_16 : checkRow 16 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem checkRow_17 : checkRow 17 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem checkRow_18 : checkRow 18 = true := by decide +kernel

private theorem finite_certificate (m : ℕ) (hm : m < 19) : checkRow m = true := by
  match m with
  | 0 => exact checkRow_0
  | 1 => exact checkRow_1
  | 2 => exact checkRow_2
  | 3 => exact checkRow_3
  | 4 => exact checkRow_4
  | 5 => exact checkRow_5
  | 6 => exact checkRow_6
  | 7 => exact checkRow_7
  | 8 => exact checkRow_8
  | 9 => exact checkRow_9
  | 10 => exact checkRow_10
  | 11 => exact checkRow_11
  | 12 => exact checkRow_12
  | 13 => exact checkRow_13
  | 14 => exact checkRow_14
  | 15 => exact checkRow_15
  | 16 => exact checkRow_16
  | 17 => exact checkRow_17
  | 18 => exact checkRow_18
  | n + 19 => omega

private theorem capacity : Capacity := by
  intro m t ht d hd hl
  have perm := ordered_gaps m t ht
  have pos : ∀ a ∈ arrangement m t, 0 < a := by
    intro a ha
    have h := perm.mem_iff.mp ha
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
      have := (List.mem_replicate.mp hi).2
      omega
    · have := (List.mem_replicate.mp h).2
      omega
  by_cases h : m < 19
  · have hm := finite_certificate m h
    unfold checkRow at hm
    exact check_sound (upto_ok hm t (by omega)) pos hd hl
  have len := perm.length_eq
  rw [List.length_append,List.length_replicate] at len
  have he := blocks_length m
  by_cases hs : 2*t ≤ m+1
  · rw [arrangement,if_pos hs] at pos ⊢
    refine big_layout (M := m+1) (c := m+1) (u := t)
      (by omega) le_rfl (by omega) hs (.inl rfl) hd ?_ pos
    nlinarith
  · rw [arrangement,if_neg hs] at pos ⊢
    refine big_layout (M := m+2) (c := t+1) (u := 0)
      (by omega) (by omega) (by omega) (by omega) (.inr rfl) hd ?_ pos
    nlinarith

theorem lm_diameter_attains_gap_bound :
    ∀ n : ℕ, 1 ≤ n → ∃ A : Finset ℕ,
      0 ∈ A ∧ A.card = n ∧ IsLMRuler A ∧ A.sup id = gapLowerBound n := by
  intro n hn
  obtain ⟨m, t, hm, ht, he⟩ := locate (n-1)
  have perm := ordered_gaps m t ht
  have len := perm.length_eq
  rw [List.length_append, List.length_replicate] at len
  have hp : (blocks n).take (n-1) = blocks m ++ List.replicate t (m+2) := by
    rw [he]
    exact prescribed (by omega) ht
  have pos : ∀ a ∈ arrangement m t, 0 < a := by
    intro a ha
    have h := perm.mem_iff.mp ha
    rw [← hp] at h
    have h' := List.mem_of_mem_take h
    unfold blocks at h'
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h'
    rw [(List.mem_replicate.mp hi).2]
    omega
  refine ⟨marks 0 (arrangement m t), start_mem _ _, ?_, ?_, ?_⟩
  · rw [marks_card _ _ pos]
    omega
  · intro d hd
    have h : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [hits_eq d h _ _ pos]
    by_cases small : d ≤ (arrangement m t).length
    · have := capacity m t ht d h small
      omega
    · have := hits_le d (arrangement m t)
      omega
  · rw [marks_sup, zero_add, perm.sum_eq]
    change _ = ((blocks n).take (n-1)).sum
    rw [hp]

end Arxiv260514229.Proof

namespace Arxiv260514229

theorem lm_diameter_attains_gap_bound :
    ∀ n : ℕ, 1 ≤ n → ∃ A : Finset ℕ,
      0 ∈ A ∧ A.card = n ∧ IsLMRuler A ∧ A.sup id = gapLowerBound n :=
  Arxiv260514229.Proof.lm_diameter_attains_gap_bound

end Arxiv260514229

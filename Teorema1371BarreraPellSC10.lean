import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Teorema #1371 de MILO — Extracto puro (`barrera_modular_soluciones_Pell_SC10`)

Origen: `FORMAL_N3/ViaC_FreyModular_y_CierreParidadSC10_8_103.lean` (líneas 554–639, Sección 8.103).
-/

namespace MILO.Teorema1371

def pellSC10 : ℕ → ℕ × ℕ
  | 0 => (36682, 16409)
  | n + 1 =>
    let p := pellSC10 n
    (9 * p.1 + 20 * p.2, 4 * p.1 + 9 * p.2)

theorem barrera_modular_soluciones_Pell_SC10 (n : ℕ) :
    (pellSC10 n).1 ^ 2 + 29 ^ 4 = 5 * (pellSC10 n).2 ^ 2 ∧
    (pellSC10 n).1 % 2 = 0 ∧
    (pellSC10 n).1 < (pellSC10 (n + 1)).1 ∧
    ¬ (29 ∣ (pellSC10 n).1) := by
  have hmain : ∀ k : ℕ,
      (pellSC10 k).1 ^ 2 + 29 ^ 4 = 5 * (pellSC10 k).2 ^ 2 ∧
      (pellSC10 k).1 % 2 = 0 ∧
      0 < (pellSC10 k).1 ∧ 0 < (pellSC10 k).2 := by
    intro k
    induction k with
    | zero =>
      simp only [pellSC10]
      norm_num
    | succ m ih =>
      rcases ih with ⟨heq, hpar, hxpos, hzpos⟩
      simp only [pellSC10]
      refine ⟨?_, ?_, by omega, by omega⟩
      · zify at heq ⊢
        calc
          (9 * ((pellSC10 m).1 : ℤ) + 20 * ((pellSC10 m).2 : ℤ)) ^ 2 + (29 : ℤ) ^ 4
            = (((pellSC10 m).1 : ℤ) ^ 2 + (29 : ℤ) ^ 4) +
              80 * ((pellSC10 m).1 : ℤ) ^ 2 + 360 * ((pellSC10 m).1 : ℤ) * ((pellSC10 m).2 : ℤ) +
              400 * ((pellSC10 m).2 : ℤ) ^ 2 := by ring
          _ = 5 * ((pellSC10 m).2 : ℤ) ^ 2 +
              80 * ((pellSC10 m).1 : ℤ) ^ 2 + 360 * ((pellSC10 m).1 : ℤ) * ((pellSC10 m).2 : ℤ) +
              400 * ((pellSC10 m).2 : ℤ) ^ 2 := by rw [heq]
          _ = 5 * (4 * ((pellSC10 m).1 : ℤ) + 9 * ((pellSC10 m).2 : ℤ)) ^ 2 := by ring
      · omega
  rcases hmain n with ⟨heq, hpar, hxpos, hzpos⟩
  refine ⟨heq, hpar, ?_, ?_⟩
  · simp only [pellSC10]; omega
  · intro h29
    have h29_z : 29 ∣ (pellSC10 n).2 := by
      have h29_sq : 29 ∣ 5 * (pellSC10 n).2 ^ 2 := by
        rw [← heq]
        exact Nat.dvd_add (dvd_pow h29 (by decide)) (dvd_pow_self 29 (by decide))
      have hp29 : Nat.Prime 29 := by norm_num
      rcases hp29.dvd_mul.mp h29_sq with h5 | hz2
      · have : ¬ (29 ∣ 5) := by norm_num
        exact absurd h5 this
      · exact hp29.dvd_of_dvd_pow hz2
    have hinv : ∀ k : ℕ, (29 ∣ (pellSC10 k).1 ∧ 29 ∣ (pellSC10 k).2) → False := by
      intro k
      induction k with
      | zero =>
        rintro ⟨h1, _⟩
        simp only [pellSC10] at h1
        exact absurd h1 (by norm_num)
      | succ m ih =>
        rintro ⟨hx, hz⟩
        simp only [pellSC10] at hx hz
        apply ih
        rcases hx with ⟨kx, hkx⟩
        rcases hz with ⟨kz, hkz⟩
        refine ⟨?_, ?_⟩
        · apply Int.ofNat_dvd.mp
          refine ⟨9 * (kx : ℤ) - 20 * (kz : ℤ), ?_⟩
          have h1z : (9 * (pellSC10 m).1 + 20 * (pellSC10 m).2 : ℤ) = 29 * (kx : ℤ) := by
            exact_mod_cast hkx
          have h2z : (4 * (pellSC10 m).1 + 9 * (pellSC10 m).2 : ℤ) = 29 * (kz : ℤ) := by
            exact_mod_cast hkz
          push_cast
          linarith
        · apply Int.ofNat_dvd.mp
          refine ⟨9 * (kz : ℤ) - 4 * (kx : ℤ), ?_⟩
          have h1z : (9 * (pellSC10 m).1 + 20 * (pellSC10 m).2 : ℤ) = 29 * (kx : ℤ) := by
            exact_mod_cast hkx
          have h2z : (4 * (pellSC10 m).1 + 9 * (pellSC10 m).2 : ℤ) = 29 * (kz : ℤ) := by
            exact_mod_cast hkz
          push_cast
          linarith
    exact hinv n ⟨h29, h29_z⟩

end MILO.Teorema1371

#print axioms MILO.Teorema1371.barrera_modular_soluciones_Pell_SC10

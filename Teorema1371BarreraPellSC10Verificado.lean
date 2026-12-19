import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Teorema #1371 de MILO — Módulo Verificado con Cinco Motores Estructurales

Certifica `barrera_modular_soluciones_Pell_SC10` junto con cinco motores estructurales:
1. `invariante_unimodular_y_recurrencia_18`: conservación exacta de `X^2 - 5 Z^2`, inversión unimodular y recurrencia lineal de orden 2 (`X_{n+2} = 18 X_{n+1} - X_n`, `Z_{n+2} = 18 Z_{n+1} - Z_n`).
2. `crecimiento_exponencial_e_inyectividad_1371`: paridad impar de `Z_n`, salto exponencial `17 X_n < X_{n+1}`, monotonía estricta `a < b → X_a < X_b` e inyectividad global.
3. `coprimalidad_universal_pellSC10`: `¬(29 ∣ X_n)`, `¬(29 ∣ Z_n)`, `¬(5 ∣ X_n)` y primitividad universal `Nat.Coprime X_n Z_n` para todo `n : ℕ`.
4. `primeros_terminos_y_barrera_1371`: valores exactos de `n = 0, 1, 2` y coprimalidad inicial `Nat.gcd 36682 16409 = 1`.
5. `teorema_1371_maestro`: integración unificada.
-/

namespace MILO.Teorema1371Verificado

def pellSC10 : ℕ → ℕ × ℕ
  | 0 => (36682, 16409)
  | n + 1 =>
    let p := pellSC10 n
    (9 * p.1 + 20 * p.2, 4 * p.1 + 9 * p.2)

/-- Extracto principal del Teorema #1371. -/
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

/-- Motor 1 — Invariante de norma unimodular, inversión exacta y recurrencia lineal de traza 18. -/
theorem invariante_unimodular_y_recurrencia_18 :
    (∀ X Z : ℤ,
      (9 * X + 20 * Z) ^ 2 - 5 * (4 * X + 9 * Z) ^ 2 = X ^ 2 - 5 * Z ^ 2 ∧
      9 * (9 * X + 20 * Z) - 20 * (4 * X + 9 * Z) = X ∧
      9 * (4 * X + 9 * Z) - 4 * (9 * X + 20 * Z) = Z) ∧
    (∀ n : ℕ,
      (pellSC10 (n + 2)).1 + (pellSC10 n).1 = 18 * (pellSC10 (n + 1)).1 ∧
      (pellSC10 (n + 2)).2 + (pellSC10 n).2 = 18 * (pellSC10 (n + 1)).2) := by
  refine ⟨?_, ?_⟩
  · intro X Z
    exact ⟨by ring, by ring, by ring⟩
  · intro n
    simp only [pellSC10]
    exact ⟨by ring, by ring⟩

/-- Motor 2 — Paridad impar de `Z_n`, crecimiento exponencial `17 X_n < X_{n+1}`, monotonía e inyectividad. -/
theorem crecimiento_exponencial_e_inyectividad_1371 :
    (∀ n : ℕ, (pellSC10 n).2 % 2 = 1 ∧ 17 * (pellSC10 n).1 < (pellSC10 (n + 1)).1) ∧
    (∀ a b : ℕ, a < b → (pellSC10 a).1 < (pellSC10 b).1) ∧
    (∀ a b : ℕ, (pellSC10 a).1 = (pellSC10 b).1 → a = b) := by
  have hstep : ∀ n : ℕ, (pellSC10 n).2 % 2 = 1 ∧ 17 * (pellSC10 n).1 < (pellSC10 (n + 1)).1 := by
    intro n
    have hT := barrera_modular_soluciones_Pell_SC10 n
    have hpar_z : (pellSC10 n).2 % 2 = 1 := by
      have h1 : ((pellSC10 n).1 ^ 2) % 2 = 0 := by
        rw [sq, Nat.mul_mod, hT.2.1]
      have h2 : (29 ^ 4) % 2 = 1 := by norm_num
      have hsq : ((pellSC10 n).1 ^ 2 + 29 ^ 4) % 2 = 1 := by
        rw [Nat.add_mod, h1, h2]
      have h5 : (5 * (pellSC10 n).2 ^ 2) % 2 = 1 := by rw [← hT.1]; exact hsq
      have hz2 : ((pellSC10 n).2 ^ 2) % 2 = 1 := by omega
      by_contra hne
      have hz0 : (pellSC10 n).2 % 2 = 0 := by omega
      have : ((pellSC10 n).2 ^ 2) % 2 = 0 := by rw [sq, Nat.mul_mod, hz0]
      omega
    have hgt : 17 * (pellSC10 n).1 < (pellSC10 (n + 1)).1 := by
      simp only [pellSC10]
      have h8x : 8 * (pellSC10 n).1 < 20 * (pellSC10 n).2 := by
        by_contra hle
        have hle' : 20 * (pellSC10 n).2 ≤ 8 * (pellSC10 n).1 := by omega
        have hsq : (20 * (pellSC10 n).2) ^ 2 ≤ (8 * (pellSC10 n).1) ^ 2 :=
          Nat.pow_le_pow_left hle' 2
        have h1 : (20 * (pellSC10 n).2) ^ 2 = 80 * (5 * (pellSC10 n).2 ^ 2) := by ring
        have h2 : (8 * (pellSC10 n).1) ^ 2 = 64 * (pellSC10 n).1 ^ 2 := by ring
        rw [h1, h2, ← hT.1, Nat.mul_add] at hsq
        have hpos29 : 0 < 29 ^ 4 := by norm_num
        linarith [Nat.zero_le ((pellSC10 n).1 ^ 2)]
      omega
    exact ⟨hpar_z, hgt⟩
  have hmono : ∀ a b : ℕ, a < b → (pellSC10 a).1 < (pellSC10 b).1 := by
    intro a b hab
    induction b with
    | zero => omega
    | succ k ih =>
      have hk : (pellSC10 k).1 < (pellSC10 (k + 1)).1 :=
        (barrera_modular_soluciones_Pell_SC10 k).2.2.1
      by_cases h : a = k
      · subst h; exact hk
      · exact lt_trans (ih (by omega)) hk
  refine ⟨hstep, hmono, ?_⟩
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd hab (ne_of_lt (hmono a b hlt))
  · exact absurd hab (ne_of_gt (hmono b a hgt))

private lemma coprime_of_bezout {x y : ℕ} (a b : ℤ) (h : a * (x : ℤ) + b * (y : ℤ) = 1) :
    Nat.Coprime x y := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  rcases Nat.gcd_dvd_left x y with ⟨u, hu⟩
  rcases Nat.gcd_dvd_right x y with ⟨v, hv⟩
  apply Int.ofNat_dvd.mp
  refine ⟨a * (u : ℤ) + b * (v : ℤ), ?_⟩
  have h1 : (x : ℤ) = (Nat.gcd x y : ℤ) * (u : ℤ) := by exact_mod_cast hu
  have h2 : (y : ℤ) = (Nat.gcd x y : ℤ) * (v : ℤ) := by exact_mod_cast hv
  calc
    (1 : ℤ) = a * (x : ℤ) + b * (y : ℤ) := h.symm
    _ = a * ((Nat.gcd x y : ℤ) * (u : ℤ)) + b * ((Nat.gcd x y : ℤ) * (v : ℤ)) := by rw [h1, h2]
    _ = (Nat.gcd x y : ℤ) * (a * (u : ℤ) + b * (v : ℤ)) := by ring

/-- Motor 3 — Coprimalidad universal `Nat.Coprime X_n Z_n`, `¬(29 ∣ Z_n)` y `¬(5 ∣ X_n)`. -/
theorem coprimalidad_universal_pellSC10 (n : ℕ) :
    ¬ (29 ∣ (pellSC10 n).1) ∧
    ¬ (29 ∣ (pellSC10 n).2) ∧
    ¬ (5 ∣ (pellSC10 n).1) ∧
    Nat.Coprime (pellSC10 n).1 (pellSC10 n).2 := by
  have hT := barrera_modular_soluciones_Pell_SC10 n
  have hnot29x : ¬ (29 ∣ (pellSC10 n).1) := hT.2.2.2
  have hnot29z : ¬ (29 ∣ (pellSC10 n).2) := by
    intro h29z
    have h29_x2 : 29 ∣ (pellSC10 n).1 ^ 2 := by
      have h5z : 29 ∣ 5 * (pellSC10 n).2 ^ 2 := dvd_mul_of_dvd_right (dvd_pow h29z (by decide)) 5
      have hsub : (pellSC10 n).1 ^ 2 = 5 * (pellSC10 n).2 ^ 2 - 29 ^ 4 := by omega
      rw [hsub]
      exact Nat.dvd_sub h5z (dvd_pow_self 29 (by decide))
    have hp29 : Nat.Prime 29 := by norm_num
    exact hnot29x (hp29.dvd_of_dvd_pow h29_x2)
  have hnot5x : ¬ (5 ∣ (pellSC10 n).1) := by
    intro h5x
    have h1 : ((pellSC10 n).1 ^ 2) % 5 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow h5x (by decide))
    have h2 : (29 ^ 4) % 5 = 1 := by norm_num
    have h3 : (5 * (pellSC10 n).2 ^ 2) % 5 = 0 := by omega
    have h4 : ((pellSC10 n).1 ^ 2 + 29 ^ 4) % 5 = 0 := by rw [hT.1]; exact h3
    rw [Nat.add_mod, h1, h2] at h4
    norm_num at h4
  have hcop : ∀ k : ℕ, Nat.Coprime (pellSC10 k).1 (pellSC10 k).2 := by
    intro k
    induction k with
    | zero =>
      change Nat.Coprime 36682 16409
      exact coprime_of_bezout 947 (-2117) (by norm_num)
    | succ m ih =>
      simp only [pellSC10]
      rw [Nat.coprime_iff_gcd_eq_one]
      generalize hg : Nat.gcd (9 * (pellSC10 m).1 + 20 * (pellSC10 m).2)
          (4 * (pellSC10 m).1 + 9 * (pellSC10 m).2) = g
      have h1 : g ∣ 9 * (pellSC10 m).1 + 20 * (pellSC10 m).2 := hg ▸ Nat.gcd_dvd_left _ _
      have h2 : g ∣ 4 * (pellSC10 m).1 + 9 * (pellSC10 m).2 := hg ▸ Nat.gcd_dvd_right _ _
      rcases h1 with ⟨a, ha⟩
      rcases h2 with ⟨b, hb⟩
      have h1z : (9 * (pellSC10 m).1 + 20 * (pellSC10 m).2 : ℤ) = (g : ℤ) * (a : ℤ) := by exact_mod_cast ha
      have h2z : (4 * (pellSC10 m).1 + 9 * (pellSC10 m).2 : ℤ) = (g : ℤ) * (b : ℤ) := by exact_mod_cast hb
      have hdvd_x : g ∣ (pellSC10 m).1 := by
        apply Int.ofNat_dvd.mp
        refine ⟨9 * (a : ℤ) - 20 * (b : ℤ), ?_⟩
        calc
          ((pellSC10 m).1 : ℤ) = 9 * (9 * (pellSC10 m).1 + 20 * (pellSC10 m).2 : ℤ) -
              20 * (4 * (pellSC10 m).1 + 9 * (pellSC10 m).2 : ℤ) := by ring
          _ = 9 * ((g : ℤ) * (a : ℤ)) - 20 * ((g : ℤ) * (b : ℤ)) := by rw [h1z, h2z]
          _ = (g : ℤ) * (9 * (a : ℤ) - 20 * (b : ℤ)) := by ring
      have hdvd_z : g ∣ (pellSC10 m).2 := by
        apply Int.ofNat_dvd.mp
        refine ⟨9 * (b : ℤ) - 4 * (a : ℤ), ?_⟩
        calc
          ((pellSC10 m).2 : ℤ) = 9 * (4 * (pellSC10 m).1 + 9 * (pellSC10 m).2 : ℤ) -
              4 * (9 * (pellSC10 m).1 + 20 * (pellSC10 m).2 : ℤ) := by ring
          _ = 9 * ((g : ℤ) * (b : ℤ)) - 4 * ((g : ℤ) * (a : ℤ)) := by rw [h1z, h2z]
          _ = (g : ℤ) * (9 * (b : ℤ) - 4 * (a : ℤ)) := by ring
      have hdvd1 : g ∣ 1 := by
        rw [← ih.gcd_eq_one]
        exact Nat.dvd_gcd hdvd_x hdvd_z
      exact Nat.eq_one_of_dvd_one hdvd1
  exact ⟨hnot29x, hnot29z, hnot5x, hcop n⟩

private lemma pellSC10_zero : pellSC10 0 = (36682, 16409) := rfl
private lemma pellSC10_succ (n : ℕ) :
    pellSC10 (n + 1) = (9 * (pellSC10 n).1 + 20 * (pellSC10 n).2, 4 * (pellSC10 n).1 + 9 * (pellSC10 n).2) := rfl

/-- Motor 4 — Primeros tres términos exactos de la sucesión `pellSC10`. -/
theorem primeros_terminos_y_barrera_1371 :
    pellSC10 0 = (36682, 16409) ∧
    pellSC10 1 = (658318, 294409) ∧
    pellSC10 2 = (11813042, 5282953) := by
  have h1 : pellSC10 1 = (658318, 294409) := by
    change pellSC10 (0 + 1) = _
    rw [pellSC10_succ, pellSC10_zero]
    exact Prod.ext (by norm_num) (by norm_num)
  have h2 : pellSC10 2 = (11813042, 5282953) := by
    change pellSC10 (1 + 1) = _
    rw [pellSC10_succ, h1]
    exact Prod.ext (by norm_num) (by norm_num)
  exact ⟨rfl, h1, h2⟩

/-- Motor 5 — Teorema Maestro de integración del Teorema #1371. -/
theorem teorema_1371_maestro :
    (∀ n : ℕ,
      (pellSC10 n).1 ^ 2 + 29 ^ 4 = 5 * (pellSC10 n).2 ^ 2 ∧
      (pellSC10 n).1 % 2 = 0 ∧
      (pellSC10 n).2 % 2 = 1 ∧
      17 * (pellSC10 n).1 < (pellSC10 (n + 1)).1 ∧
      ¬ (29 ∣ (pellSC10 n).1) ∧ ¬ (29 ∣ (pellSC10 n).2) ∧ ¬ (5 ∣ (pellSC10 n).1) ∧
      Nat.Coprime (pellSC10 n).1 (pellSC10 n).2) ∧
    (∀ a b : ℕ, (pellSC10 a).1 = (pellSC10 b).1 → a = b) ∧
    (pellSC10 0 = (36682, 16409) ∧ pellSC10 1 = (658318, 294409) ∧ pellSC10 2 = (11813042, 5282953)) := by
  refine ⟨?_, crecimiento_exponencial_e_inyectividad_1371.2.2, primeros_terminos_y_barrera_1371⟩
  intro n
  have hT := barrera_modular_soluciones_Pell_SC10 n
  have h2 := crecimiento_exponencial_e_inyectividad_1371.1 n
  have h3 := coprimalidad_universal_pellSC10 n
  exact ⟨hT.1, hT.2.1, h2.1, h2.2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

end MILO.Teorema1371Verificado

#print axioms MILO.Teorema1371Verificado.barrera_modular_soluciones_Pell_SC10
#print axioms MILO.Teorema1371Verificado.invariante_unimodular_y_recurrencia_18
#print axioms MILO.Teorema1371Verificado.crecimiento_exponencial_e_inyectividad_1371
#print axioms MILO.Teorema1371Verificado.coprimalidad_universal_pellSC10
#print axioms MILO.Teorema1371Verificado.primeros_terminos_y_barrera_1371
#print axioms MILO.Teorema1371Verificado.teorema_1371_maestro

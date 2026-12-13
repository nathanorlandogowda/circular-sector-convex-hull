/-
  C91Mut.lean — Hypothesis-Indispensability Mutation Controls for C91Burer
  (Pure Lean 4.36.0, zero external dependencies, zero `sorry`, zero `native_decide`)

  Proves that BOTH non-Shor ingredients of our minimal exact relaxation R_min for the
  quarter-disk are STRICTLY INDISPENSABLE:
  - `mut1_drop_cut26b`: Dropping Cut (26b) leaves R_shor \cap R_ksoc strictly larger than G
    (exact rational witness strictly inside R_shor \cap R_ksoc achieving Ex2 < 0).
  - `mut2_drop_socrlt`: Dropping the 2 SOCRLT constraints leaves R_shor \cap (26) strictly
    larger than G (exact rational witness strictly inside R_shor \cap (26) violating 5*x1*(1 - 3/5 x1 - 4/5 x2) >= 0).
-/
import C91Burer

namespace C91Mut
open C91Burer

-- Mutation Control 1: Drop Cut (26b) on quarter-disk (b = (1, 1)), scaled by D = 50
def mut1_vec : Array Int := #[50, 31, 23, 29, 9, 20]
def mut1_Y_M : Array (Array Int) := #[
  #[1222500, 757950, 562350],
  #[757950, 709050, 220050],
  #[562350, 220050, 489000],
]
def mut1_Y_w : Array Int := #[489, 1, 161150]
def mut1_Y_c : Array (Array Int) := #[
  #[50, 31, 23],
  #[0, 489, -263],
  #[0, 0, 1],
]
theorem mut1_Y_valid : checkSOS 3 mut1_Y_M mut1_Y_w mut1_Y_c = true := by decide
def mut1_K_M : Array (Array Int) := #[
  #[1764805835185851566612364819840, 1013129275754840714166357581760, 751676559431010852446007238080, 1241900402538191843171664132480, 947766096673883248736269995840, 294134305864308594435394136640, 947766096673883248736269995840, 294134305864308594435394136640, 653631790809574654300875859200],
  #[1013129275754840714166357581760, 1764805835185851566612364819840, 0, 947766096673883248736269995840, 1241900402538191843171664132480, 0, 294134305864308594435394136640, 947766096673883248736269995840, 0],
  #[751676559431010852446007238080, 0, 1764805835185851566612364819840, 294134305864308594435394136640, 0, 1241900402538191843171664132480, 653631790809574654300875859200, 0, 947766096673883248736269995840],
  #[1241900402538191843171664132480, 947766096673883248736269995840, 294134305864308594435394136640, 1764805835185851566612364819840, 1013129275754840714166357581760, 751676559431010852446007238080, 0, 0, 0],
  #[947766096673883248736269995840, 1241900402538191843171664132480, 0, 1013129275754840714166357581760, 1764805835185851566612364819840, 0, 0, 0, 0],
  #[294134305864308594435394136640, 0, 1241900402538191843171664132480, 751676559431010852446007238080, 0, 1764805835185851566612364819840, 0, 0, 0],
  #[947766096673883248736269995840, 294134305864308594435394136640, 653631790809574654300875859200, 0, 0, 0, 1764805835185851566612364819840, 1013129275754840714166357581760, 751676559431010852446007238080],
  #[294134305864308594435394136640, 947766096673883248736269995840, 0, 0, 0, 0, 1013129275754840714166357581760, 1764805835185851566612364819840, 0],
  #[653631790809574654300875859200, 0, 947766096673883248736269995840, 0, 0, 0, 751676559431010852446007238080, 0, 1764805835185851566612364819840],
]
def mut1_K_w : Array Int := #[605214621119976531760070240, 309572696225051934404128, 114841484083487007924112, 3485003492347363280, 1471332124899756360, 4090052221195660439769, 690028057078101639, 10031681973588478560, 458831690243532026186353464240]
def mut1_K_c : Array (Array Int) := #[
  #[54, 31, 23, 38, 29, 9, 29, 9, 20],
  #[0, 1955, -713, 388, 1153, -279, -413, 1287, -620],
  #[0, 0, 3348, -388, -388, 2744, 413, 413, 1385],
  #[0, 0, 0, 487132, 112156, 412612, -352802, -202142, -190721],
  #[0, 0, 0, 0, 729568, -90720, -191227, -484357, 6089],
  #[0, 0, 0, 0, 0, 7360, 5249, 5249, -10759],
  #[0, 0, 0, 0, 0, 0, 919307, 792347, 400243],
  #[0, 0, 0, 0, 0, 0, 0, 122261, -37076],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1],
]
theorem mut1_K_valid : checkSOS 9 mut1_K_M mut1_K_w mut1_K_c = true := by decide

def checkMut1 : Bool :=
  let t := mut1_vec.getD 0 0; let x1 := mut1_vec.getD 1 0; let x2 := mut1_vec.getD 2 0
  let X11 := mut1_vec.getD 3 0; let X12 := mut1_vec.getD 4 0; let X22 := mut1_vec.getD 5 0
  let Yref : Array (Array Int) := #[#[t, x1, x2], #[x1, X11, X12], #[x2, X12, X22]]
  let bx := x1 + x2; let Xb1 := X11 + X12; let Xb2 := X12 + X22
  let B1 : Array (Array Int) := #[#[bx, x1, x2], #[x1, bx, 0], #[x2, 0, bx]]
  let M0 : Array (Array Int) := #[#[Xb1, X11, X12], #[X11, Xb1, 0], #[X12, 0, Xb1]]
  let M1 : Array (Array Int) := #[#[Xb2, X12, X22], #[X12, Xb2, 0], #[X22, 0, Xb2]]
  let Z : Array (Array Int) := #[#[0, 0, 0], #[0, 0, 0], #[0, 0, 0]]
  let Kref : Array (Array Int) := #[B1[0]! ++ M0[0]! ++ M1[0]!, B1[1]! ++ M0[1]! ++ M1[1]!, B1[2]! ++ M0[2]! ++ M1[2]!,
                M0[0]! ++ B1[0]! ++ Z[0]!,  M0[1]! ++ B1[1]! ++ Z[1]!,  M0[2]! ++ B1[2]! ++ Z[2]!,
                M1[0]! ++ Z[0]!  ++ B1[0]!, M1[1]! ++ Z[1]!  ++ B1[1]!, M1[2]! ++ Z[2]!  ++ B1[2]!]
  let okY := (List.range 3).all fun i => (List.range 3).all fun j => matGet mut1_Y_M i j == 24450 * matGet Yref i j
  let okK := (List.range 9).all fun i => (List.range 9).all fun j => matGet mut1_K_M i j == 32681589540478732715043792960 * matGet Kref i j
  -- Quarter-disk Shor bounds + strict violation of Eltved-Burer Example 2 (2*x1 + x2 - 2*X11 - X12 - X22 < 0)
  okY && okK && (t == 50) && (X11 + X22 <= t) && (X12 >= 0) && (x1 >= 0) && (x2 >= 0) &&
  (2 * x1 + x2 - 2 * X11 - X12 - X22 < 0)

theorem mut1_check : checkMut1 = true := by decide

theorem mut1_drop_cut26b :
    checkMut1 = true ∧
    (∀ v : Fin 3 → Int, 0 ≤ quadForm 3 mut1_Y_M v) ∧
    (∀ v : Fin 9 → Int, 0 ≤ quadForm 9 mut1_K_M v) :=
  ⟨mut1_check, sos_psd 3 _ _ _ mut1_Y_valid, sos_psd 9 _ _ _ mut1_K_valid⟩

-- Mutation Control 2: Drop SOCRLT on quarter-disk (keep Shor + BOTH Cuts 26a & 26b!), scaled by D = 20
def mut2_vec : Array Int := #[20, 2, 11, 2, 2, 8]
def mut2_Y_M : Array (Array Int) := #[
  #[400, 40, 220],
  #[40, 40, 40],
  #[220, 40, 160],
]
def mut2_Y_w : Array Int := #[1, 9, 30]
def mut2_Y_c : Array (Array Int) := #[
  #[20, 2, 11],
  #[0, 2, 1],
  #[0, 0, 1],
]
theorem mut2_Y_valid : checkSOS 3 mut2_Y_M mut2_Y_w mut2_Y_c = true := by decide

def checkMut2 : Bool :=
  let t := mut2_vec.getD 0 0; let x1 := mut2_vec.getD 1 0; let x2 := mut2_vec.getD 2 0
  let X11 := mut2_vec.getD 3 0; let X12 := mut2_vec.getD 4 0; let X22 := mut2_vec.getD 5 0
  let Yref := #[#[t, x1, x2], #[x1, X11, X12], #[x2, X12, X22]]
  let okY := (List.range 3).all fun i => (List.range 3).all fun j => matGet mut2_Y_M i j == 20 * matGet Yref i j
  let y1 := X11 + X12 - x1; let y2 := X12 + X22 - x2
  let u1 := if y1 > 0 then y1 else 0; let u2 := if y2 > 0 then y2 else 0
  let v1 := if y1 < 0 then -y1 else 0; let v2 := if y2 < 0 then -y2 else 0
  let lhs26a := t - (X11 + X22)
  let lhs26b := (x1 + x2) - (X11 + X22)
  -- Satisfies Shor + Cut 26a + Cut 26b, YET violates valid SOCRLT inequality 5*x1 - 3*X11 - 4*X12 >= 0!
  okY && (t == 20) && (X11 + X22 <= t) && (X12 >= 0) && (x1 >= 0) && (x2 >= 0) &&
  (lhs26a >= 0) && (v1 * v1 + v2 * v2 <= lhs26a * lhs26a) &&
  (lhs26b >= 0) && (u1 * u1 + u2 * u2 <= lhs26b * lhs26b) &&
  (5 * x1 - 3 * X11 - 4 * X12 < 0)

theorem mut2_check : checkMut2 = true := by decide

theorem mut2_drop_socrlt :
    checkMut2 = true ∧
    (∀ v : Fin 3 → Int, 0 ≤ quadForm 3 mut2_Y_M v) :=
  ⟨mut2_check, sos_psd 3 _ _ _ mut2_Y_valid⟩

end C91Mut

#print axioms C91Mut.mut1_drop_cut26b
#print axioms C91Mut.mut2_drop_socrlt

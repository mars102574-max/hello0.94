import Direct300.Schedule

namespace Direct300.S9316

def slice : Slice := ⟨31921796338, 31925069951, 108462206998, 108473850947, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204601 := by decide +kernel

def plan : Schedule 31921796338 31925069951 108462206998 108473850947 :=
  .leaf slice bounds.1

end Direct300.S9316

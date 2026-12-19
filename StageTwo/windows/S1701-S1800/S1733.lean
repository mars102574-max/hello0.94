import Direct300.Schedule

namespace Direct300.S1733

def slice : Slice := ⟨6416546365, 6420073450, 20163342313, 20174987325, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220443 := by decide +kernel

def plan : Schedule 6416546365 6420073450 20163342313 20174987325 :=
  .leaf slice bounds.1

end Direct300.S1733

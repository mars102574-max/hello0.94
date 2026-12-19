import Direct300.Schedule

namespace Direct300.S4911

def slice : Slice := ⟨17322040466, 17325406134, 57170609866, 57182253816, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210355 := by decide +kernel

def plan : Schedule 17322040466 17325406134 57170609866 57182253816 :=
  .leaf slice bounds.1

end Direct300.S4911

import Direct300.Schedule

namespace Direct300.S4731

def slice : Slice := ⟨16715723565, 16719094758, 55074698973, 55086342923, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210700 := by decide +kernel

def plan : Schedule 16715723565 16719094758 55074698973 55086342923 :=
  .leaf slice bounds.1

end Direct300.S4731

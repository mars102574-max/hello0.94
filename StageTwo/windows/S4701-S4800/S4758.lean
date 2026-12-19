import Direct300.Schedule

namespace Direct300.S4758

def slice : Slice := ⟨16806734806, 16810105156, 55389085606, 55400729557, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210647 := by decide +kernel

def plan : Schedule 16806734806 16810105156 55389085606 55400729557 :=
  .leaf slice bounds.1

end Direct300.S4758

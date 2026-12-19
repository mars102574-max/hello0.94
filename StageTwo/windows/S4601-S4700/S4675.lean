import Direct300.Schedule

namespace Direct300.S4675

def slice : Slice := ⟨16526886536, 16530259495, 54422637805, 54434281755, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210810 := by decide +kernel

def plan : Schedule 16526886536 16530259495 54422637805 54434281755 :=
  .leaf slice bounds.1

end Direct300.S4675

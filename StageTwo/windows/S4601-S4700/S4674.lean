import Direct300.Schedule

namespace Direct300.S4674

def slice : Slice := ⟨16523513546, 16526886536, 54410993857, 54422637805, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210812 := by decide +kernel

def plan : Schedule 16523513546 16526886536 54410993857 54422637805 :=
  .leaf slice bounds.1

end Direct300.S4674

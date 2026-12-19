import Direct300.Schedule

namespace Direct300.S5110

def slice : Slice := ⟨17991224257, 17994584067, 59487755796, 59499399746, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209989 := by decide +kernel

def plan : Schedule 17991224257 17994584067 59487755796 59499399746 :=
  .leaf slice bounds.1

end Direct300.S5110

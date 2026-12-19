import Direct300.Schedule

namespace Direct300.S6932

def slice : Slice := ⟨24070223739, 24073539231, 80703031617, 80714675565, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207219 := by decide +kernel

def plan : Schedule 24070223739 24073539231 80703031617 80714675565 :=
  .leaf slice bounds.1

end Direct300.S6932

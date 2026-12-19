import Direct300.Schedule

namespace Direct300.S9324

def slice : Slice := ⟨31947984822, 31951258315, 108555358592, 108567002542, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204594 := by decide +kernel

def plan : Schedule 31947984822 31951258315 108555358592 108567002542 :=
  .leaf slice bounds.1

end Direct300.S9324

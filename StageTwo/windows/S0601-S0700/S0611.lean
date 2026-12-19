import Direct300.Schedule

namespace Direct300.S0611

def slice : Slice := ⟨2380639911, 2384339797, 7105243946, 7116875916, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231243 := by decide +kernel

def plan : Schedule 2380639911 2384339797 7105243946 7116875916 :=
  .leaf slice bounds.1

end Direct300.S0611

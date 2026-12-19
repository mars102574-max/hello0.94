import Direct300.Schedule

namespace Direct300.S2886

def slice : Slice := ⟨10432484750, 10435931104, 33590038185, 33601683193, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215398 := by decide +kernel

def plan : Schedule 10432484750 10435931104 33590038185 33601683193 :=
  .leaf slice bounds.1

end Direct300.S2886

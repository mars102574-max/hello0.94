import Direct300.Schedule

namespace Direct300.S0805

def slice : Slice := ⟨3093513197, 3097164697, 9361846050, 9373478020, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228219 := by decide +kernel

def plan : Schedule 3093513197 3097164697 9361846050 9373478020 :=
  .leaf slice bounds.1

end Direct300.S0805

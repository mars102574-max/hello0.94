import Direct300.Schedule

namespace Direct300.S5968

def slice : Slice := ⟨20863940756, 20867277866, 69478264385, 69489908336, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208570 := by decide +kernel

def plan : Schedule 20863940756 20867277866 69478264385 69489908336 :=
  .leaf slice bounds.1

end Direct300.S5968

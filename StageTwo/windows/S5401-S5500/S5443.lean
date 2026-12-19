import Direct300.Schedule

namespace Direct300.S5443

def slice : Slice := ⟨19108484612, 19111835152, 63365190950, 63376834898, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209409 := by decide +kernel

def plan : Schedule 19108484612 19111835152 63365190950 63376834898 :=
  .leaf slice bounds.1

end Direct300.S5443

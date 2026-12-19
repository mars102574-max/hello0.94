import Direct300.Schedule

namespace Direct300.S2672

def slice : Slice := ⟨9693696860, 9697155176, 31098006168, 31109651176, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216145 := by decide +kernel

def plan : Schedule 9693696860 9697155176 31098006168 31109651176 :=
  .leaf slice bounds.1

end Direct300.S2672

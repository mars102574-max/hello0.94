import Direct300.Schedule

namespace Direct300.S2436

def slice : Slice := ⟨8875848670, 8879321452, 28349783941, 28361428952, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217049 := by decide +kernel

def plan : Schedule 8875848670 8879321452 28349783941 28361428952 :=
  .leaf slice bounds.1

end Direct300.S2436

import Direct300.Schedule

namespace Direct300.S0693

def slice : Slice := ⟨2683108464, 2686786099, 8059065453, 8070697424, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229853 := by decide +kernel

def plan : Schedule 2683108464 2686786099 8059065453 8070697424 :=
  .leaf slice bounds.1

end Direct300.S0693

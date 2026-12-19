import Direct300.Schedule

namespace Direct300.S0364

def slice : Slice := ⟨1455817016, 1459620495, 4231072177, 4242732442, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 237718 := by decide +kernel

def plan : Schedule 1455817016 1459620495 4231072177 4242732442 :=
  .leaf slice bounds.1

end Direct300.S0364

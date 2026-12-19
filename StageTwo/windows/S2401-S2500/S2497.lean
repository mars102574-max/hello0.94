import Direct300.Schedule

namespace Direct300.S2497

def slice : Slice := ⟨9087571402, 9091040303, 29060129518, 29071774527, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216807 := by decide +kernel

def plan : Schedule 9087571402 9091040303 29060129518 29071774527 :=
  .leaf slice bounds.1

end Direct300.S2497

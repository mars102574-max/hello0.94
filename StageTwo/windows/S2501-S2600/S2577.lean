import Direct300.Schedule

namespace Direct300.S2577

def slice : Slice := ⟨9364887402, 9368351367, 29991730272, 30003375281, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216498 := by decide +kernel

def plan : Schedule 9364887402 9368351367 29991730272 30003375281 :=
  .leaf slice bounds.1

end Direct300.S2577

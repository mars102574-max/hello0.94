import Direct300.Schedule

namespace Direct300.S2990

def slice : Slice := ⟨10790622100, 10794062985, 34801119166, 34812764175, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215056 := by decide +kernel

def plan : Schedule 10790622100 10794062985 34801119166 34812764175 :=
  .leaf slice bounds.1

end Direct300.S2990

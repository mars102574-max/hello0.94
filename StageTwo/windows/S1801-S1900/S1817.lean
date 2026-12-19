import Direct300.Schedule

namespace Direct300.S1817

def slice : Slice := ⟨6712501289, 6716020726, 21141523105, 21153168118, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 219965 := by decide +kernel

def plan : Schedule 6712501289 6716020726 21141523105 21153168118 :=
  .leaf slice bounds.1

end Direct300.S1817

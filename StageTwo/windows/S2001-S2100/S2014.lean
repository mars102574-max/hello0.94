import Direct300.Schedule

namespace Direct300.S2014

def slice : Slice := ⟨7404180829, 7407683745, 23435589963, 23447234972, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218933 := by decide +kernel

def plan : Schedule 7404180829 7407683745 23435589963 23447234972 :=
  .leaf slice bounds.1

end Direct300.S2014

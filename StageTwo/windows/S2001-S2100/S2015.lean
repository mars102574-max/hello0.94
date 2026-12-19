import Direct300.Schedule

namespace Direct300.S2015

def slice : Slice := ⟨7407683745, 7411186582, 23447234972, 23458879983, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218928 := by decide +kernel

def plan : Schedule 7407683745 7411186582 23447234972 23458879983 :=
  .leaf slice bounds.1

end Direct300.S2015

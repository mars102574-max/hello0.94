import Direct300.Schedule

namespace Direct300.S0373

def slice : Slice := ⟨1490029940, 1493828844, 4336014573, 4347674839, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 237432 := by decide +kernel

def plan : Schedule 1490029940 1493828844 4336014573 4347674839 :=
  .leaf slice bounds.1

end Direct300.S0373

import Direct300.Schedule

namespace Direct300.S1965

def slice : Slice := ⟨7232439902, 7235946757, 22864984500, 22876629511, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219179 := by decide +kernel

def plan : Schedule 7232439902 7235946757 22864984500 22876629511 :=
  .leaf slice bounds.1

end Direct300.S1965

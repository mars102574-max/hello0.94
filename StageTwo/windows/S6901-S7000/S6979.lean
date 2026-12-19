import Direct300.Schedule

namespace Direct300.S6979

def slice : Slice := ⟨24226029565, 24229344089, 81250297236, 81261941187, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207158 := by decide +kernel

def plan : Schedule 24226029565 24229344089 81250297236 81261941187 :=
  .leaf slice bounds.1

end Direct300.S6979

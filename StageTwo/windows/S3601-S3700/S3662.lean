import Direct300.Schedule

namespace Direct300.S3662

def slice : Slice := ⟨13092114576, 13095524463, 42626565502, 42638210511, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213118 := by decide +kernel

def plan : Schedule 13092114576 13095524463 42626565502 42638210511 :=
  .leaf slice bounds.1

end Direct300.S3662

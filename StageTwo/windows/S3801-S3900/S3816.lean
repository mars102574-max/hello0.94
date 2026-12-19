import Direct300.Schedule

namespace Direct300.S3816

def slice : Slice := ⟨13616756893, 13620160549, 44419896954, 44431541965, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212729 := by decide +kernel

def plan : Schedule 13616756893 13620160549 44419896954 44431541965 :=
  .leaf slice bounds.1

end Direct300.S3816

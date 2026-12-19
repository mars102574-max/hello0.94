import Direct300.Schedule

namespace Direct300.S3686

def slice : Slice := ⟨13173940472, 13177349369, 42906045730, 42917690737, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213057 := by decide +kernel

def plan : Schedule 13173940472 13177349369 42906045730 42917690737 :=
  .leaf slice bounds.1

end Direct300.S3686

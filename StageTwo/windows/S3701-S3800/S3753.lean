import Direct300.Schedule

namespace Direct300.S3753

def slice : Slice := ⟨13402246334, 13405652506, 43686261359, 43697906370, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212886 := by decide +kernel

def plan : Schedule 13402246334 13405652506 43686261359 43697906370 :=
  .leaf slice bounds.1

end Direct300.S3753

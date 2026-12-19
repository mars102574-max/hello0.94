import Direct300.Schedule

namespace Direct300.S3845

def slice : Slice := ⟨13715446880, 13718849392, 44757602229, 44769247236, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212657 := by decide +kernel

def plan : Schedule 13715446880 13718849392 44757602229 44769247236 :=
  .leaf slice bounds.1

end Direct300.S3845

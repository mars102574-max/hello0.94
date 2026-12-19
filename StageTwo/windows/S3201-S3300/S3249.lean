import Direct300.Schedule

namespace Direct300.S3249

def slice : Slice := ⟨11680139285, 11683567402, 37817176607, 37828821618, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214258 := by decide +kernel

def plan : Schedule 11680139285 11683567402 37817176607 37828821618 :=
  .leaf slice bounds.1

end Direct300.S3249

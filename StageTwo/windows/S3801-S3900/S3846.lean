import Direct300.Schedule

namespace Direct300.S3846

def slice : Slice := ⟨13718849392, 13722251866, 44769247236, 44780892248, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212655 := by decide +kernel

def plan : Schedule 13718849392 13722251866 44769247236 44780892248 :=
  .leaf slice bounds.1

end Direct300.S3846

import Direct300.Schedule

namespace Direct300.S3293

def slice : Slice := ⟨11830932044, 11834358102, 38329557023, 38341202032, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214129 := by decide +kernel

def plan : Schedule 11830932044 11834358102 38329557023 38341202032 :=
  .leaf slice bounds.1

end Direct300.S3293

import Direct300.Schedule

namespace Direct300.S3955

def slice : Slice := ⟨14089490369, 14092888630, 46038553265, 46050198274, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212392 := by decide +kernel

def plan : Schedule 14089490369 14092888630 46038553265 46050198274 :=
  .leaf slice bounds.1

end Direct300.S3955

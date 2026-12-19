import Direct300.Schedule

namespace Direct300.S3954

def slice : Slice := ⟨14086092069, 14089490369, 46026908254, 46038553265, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212394 := by decide +kernel

def plan : Schedule 14086092069 14089490369 46026908254 46038553265 :=
  .leaf slice bounds.1

end Direct300.S3954

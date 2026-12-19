import Direct300.Schedule

namespace Direct300.S3981

def slice : Slice := ⟨14177832817, 14181230092, 46341323509, 46352968518, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212330 := by decide +kernel

def plan : Schedule 14177832817 14181230092 46341323509 46352968518 :=
  .leaf slice bounds.1

end Direct300.S3981

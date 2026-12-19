import Direct300.Schedule

namespace Direct300.S3937

def slice : Slice := ⟨14028315148, 14031714096, 45828943095, 45840588104, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212435 := by decide +kernel

def plan : Schedule 14028315148 14031714096 45828943095 45840588104 :=
  .leaf slice bounds.1

end Direct300.S3937

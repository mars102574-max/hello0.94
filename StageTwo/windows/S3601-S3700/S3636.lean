import Direct300.Schedule

namespace Direct300.S3636

def slice : Slice := ⟨13003442947, 13006853914, 42323795257, 42335440266, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213186 := by decide +kernel

def plan : Schedule 13003442947 13006853914 42323795257 42335440266 :=
  .leaf slice bounds.1

end Direct300.S3636

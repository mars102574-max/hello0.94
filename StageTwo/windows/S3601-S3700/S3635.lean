import Direct300.Schedule

namespace Direct300.S3635

def slice : Slice := ⟨13000031938, 13003442947, 42312150248, 42323795257, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213189 := by decide +kernel

def plan : Schedule 13000031938 13003442947 42312150248 42323795257 :=
  .leaf slice bounds.1

end Direct300.S3635

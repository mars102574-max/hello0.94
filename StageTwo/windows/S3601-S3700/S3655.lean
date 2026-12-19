import Direct300.Schedule

namespace Direct300.S3655

def slice : Slice := ⟨13068244207, 13071654384, 42545050436, 42556695445, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213137 := by decide +kernel

def plan : Schedule 13068244207 13071654384 42545050436 42556695445 :=
  .leaf slice bounds.1

end Direct300.S3655

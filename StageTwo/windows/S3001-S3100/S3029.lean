import Direct300.Schedule

namespace Direct300.S3029

def slice : Slice := ⟨10924778558, 10928217445, 35255274534, 35266919543, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214931 := by decide +kernel

def plan : Schedule 10924778558 10928217445 35255274534 35266919543 :=
  .leaf slice bounds.1

end Direct300.S3029

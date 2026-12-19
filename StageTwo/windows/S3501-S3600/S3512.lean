import Direct300.Schedule

namespace Direct300.S3512

def slice : Slice := ⟨12580155700, 12583571937, 40879814089, 40891459098, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213515 := by decide +kernel

def plan : Schedule 12580155700 12583571937 40879814089 40891459098 :=
  .leaf slice bounds.1

end Direct300.S3512

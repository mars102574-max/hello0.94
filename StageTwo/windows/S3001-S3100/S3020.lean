import Direct300.Schedule

namespace Direct300.S3020

def slice : Slice := ⟨10893826284, 10897265629, 35150469450, 35162114457, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214960 := by decide +kernel

def plan : Schedule 10893826284 10897265629 35150469450 35162114457 :=
  .leaf slice bounds.1

end Direct300.S3020

import Direct300.Schedule

namespace Direct300.S3557

def slice : Slice := ⟨12733843685, 12737257986, 41403839514, 41415484520, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 213394 := by decide +kernel

def plan : Schedule 12733843685 12737257986 41403839514 41415484520 :=
  .leaf slice bounds.1

end Direct300.S3557

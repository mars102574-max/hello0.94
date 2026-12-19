import Direct300.Schedule

namespace Direct300.S3681

def slice : Slice := ⟨13156895368, 13160304471, 42847820682, 42859465691, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213069 := by decide +kernel

def plan : Schedule 13156895368 13160304471 42847820682 42859465691 :=
  .leaf slice bounds.1

end Direct300.S3681

import Direct300.Schedule

namespace Direct300.S6770

def slice : Slice := ⟨23532838394, 23536157282, 78816711810, 78828355759, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207431 := by decide +kernel

def plan : Schedule 23532838394 23536157282 78816711810 78828355759 :=
  .leaf slice bounds.1

end Direct300.S6770

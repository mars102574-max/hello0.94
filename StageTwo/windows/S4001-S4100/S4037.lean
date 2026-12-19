import Direct300.Schedule

namespace Direct300.S4037

def slice : Slice := ⟨14368022310, 14371417485, 46993444037, 47005089048, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212199 := by decide +kernel

def plan : Schedule 14368022310 14371417485 46993444037 47005089048 :=
  .leaf slice bounds.1

end Direct300.S4037

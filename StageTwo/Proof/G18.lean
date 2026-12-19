import windows.«S1701-S1800».S1701
import windows.«S1701-S1800».S1702
import windows.«S1701-S1800».S1703
import windows.«S1701-S1800».S1704
import windows.«S1701-S1800».S1705
import windows.«S1701-S1800».S1706
import windows.«S1701-S1800».S1707
import windows.«S1701-S1800».S1708
import windows.«S1701-S1800».S1709
import windows.«S1701-S1800».S1710
import windows.«S1701-S1800».S1711
import windows.«S1701-S1800».S1712
import windows.«S1701-S1800».S1713
import windows.«S1701-S1800».S1714
import windows.«S1701-S1800».S1715
import windows.«S1701-S1800».S1716
import windows.«S1701-S1800».S1717
import windows.«S1701-S1800».S1718
import windows.«S1701-S1800».S1719
import windows.«S1701-S1800».S1720
import windows.«S1701-S1800».S1721
import windows.«S1701-S1800».S1722
import windows.«S1701-S1800».S1723
import windows.«S1701-S1800».S1724
import windows.«S1701-S1800».S1725
import windows.«S1701-S1800».S1726
import windows.«S1701-S1800».S1727
import windows.«S1701-S1800».S1728
import windows.«S1701-S1800».S1729
import windows.«S1701-S1800».S1730
import windows.«S1701-S1800».S1731
import windows.«S1701-S1800».S1732
import windows.«S1701-S1800».S1733
import windows.«S1701-S1800».S1734
import windows.«S1701-S1800».S1735
import windows.«S1701-S1800».S1736
import windows.«S1701-S1800».S1737
import windows.«S1701-S1800».S1738
import windows.«S1701-S1800».S1739
import windows.«S1701-S1800».S1740
import windows.«S1701-S1800».S1741
import windows.«S1701-S1800».S1742
import windows.«S1701-S1800».S1743
import windows.«S1701-S1800».S1744
import windows.«S1701-S1800».S1745
import windows.«S1701-S1800».S1746
import windows.«S1701-S1800».S1747
import windows.«S1701-S1800».S1748
import windows.«S1701-S1800».S1749
import windows.«S1701-S1800».S1750
import windows.«S1701-S1800».S1751
import windows.«S1701-S1800».S1752
import windows.«S1701-S1800».S1753
import windows.«S1701-S1800».S1754
import windows.«S1701-S1800».S1755
import windows.«S1701-S1800».S1756
import windows.«S1701-S1800».S1757
import windows.«S1701-S1800».S1758
import windows.«S1701-S1800».S1759
import windows.«S1701-S1800».S1760
import windows.«S1701-S1800».S1761
import windows.«S1701-S1800».S1762
import windows.«S1701-S1800».S1763
import windows.«S1701-S1800».S1764
import windows.«S1701-S1800».S1765
import windows.«S1701-S1800».S1766
import windows.«S1701-S1800».S1767
import windows.«S1701-S1800».S1768
import windows.«S1701-S1800».S1769
import windows.«S1701-S1800».S1770
import windows.«S1701-S1800».S1771
import windows.«S1701-S1800».S1772
import windows.«S1701-S1800».S1773
import windows.«S1701-S1800».S1774
import windows.«S1701-S1800».S1775
import windows.«S1701-S1800».S1776
import windows.«S1701-S1800».S1777
import windows.«S1701-S1800».S1778
import windows.«S1701-S1800».S1779
import windows.«S1701-S1800».S1780
import windows.«S1701-S1800».S1781
import windows.«S1701-S1800».S1782
import windows.«S1701-S1800».S1783
import windows.«S1701-S1800».S1784
import windows.«S1701-S1800».S1785
import windows.«S1701-S1800».S1786
import windows.«S1701-S1800».S1787
import windows.«S1701-S1800».S1788
import windows.«S1701-S1800».S1789
import windows.«S1701-S1800».S1790
import windows.«S1701-S1800».S1791
import windows.«S1701-S1800».S1792
import windows.«S1701-S1800».S1793
import windows.«S1701-S1800».S1794
import windows.«S1701-S1800».S1795
import windows.«S1701-S1800».S1796
import windows.«S1701-S1800».S1797
import windows.«S1701-S1800».S1798
import windows.«S1701-S1800».S1799
import windows.«S1701-S1800».S1800

namespace Direct300.Proof.G18
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block18 : Solved Direct300.G18.b18 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S1701.solved
              (Solved.join S1702.solved S1703.solved))
            (Solved.join
              S1704.solved
              (Solved.join S1705.solved S1706.solved)))
          (Solved.join
            (Solved.join
              S1707.solved
              (Solved.join S1708.solved S1709.solved))
            (Solved.join
              S1710.solved
              (Solved.join S1711.solved S1712.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S1713.solved
              (Solved.join S1714.solved S1715.solved))
            (Solved.join
              S1716.solved
              (Solved.join S1717.solved S1718.solved)))
          (Solved.join
            (Solved.join
              S1719.solved
              (Solved.join S1720.solved S1721.solved))
            (Solved.join
              (Solved.join S1722.solved S1723.solved)
              (Solved.join S1724.solved S1725.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S1726.solved
              (Solved.join S1727.solved S1728.solved))
            (Solved.join
              S1729.solved
              (Solved.join S1730.solved S1731.solved)))
          (Solved.join
            (Solved.join
              S1732.solved
              (Solved.join S1733.solved S1734.solved))
            (Solved.join
              S1735.solved
              (Solved.join S1736.solved S1737.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S1738.solved
              (Solved.join S1739.solved S1740.solved))
            (Solved.join
              S1741.solved
              (Solved.join S1742.solved S1743.solved)))
          (Solved.join
            (Solved.join
              S1744.solved
              (Solved.join S1745.solved S1746.solved))
            (Solved.join
              (Solved.join S1747.solved S1748.solved)
              (Solved.join S1749.solved S1750.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S1751.solved
              (Solved.join S1752.solved S1753.solved))
            (Solved.join
              S1754.solved
              (Solved.join S1755.solved S1756.solved)))
          (Solved.join
            (Solved.join
              S1757.solved
              (Solved.join S1758.solved S1759.solved))
            (Solved.join
              S1760.solved
              (Solved.join S1761.solved S1762.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S1763.solved
              (Solved.join S1764.solved S1765.solved))
            (Solved.join
              S1766.solved
              (Solved.join S1767.solved S1768.solved)))
          (Solved.join
            (Solved.join
              S1769.solved
              (Solved.join S1770.solved S1771.solved))
            (Solved.join
              (Solved.join S1772.solved S1773.solved)
              (Solved.join S1774.solved S1775.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S1776.solved
              (Solved.join S1777.solved S1778.solved))
            (Solved.join
              S1779.solved
              (Solved.join S1780.solved S1781.solved)))
          (Solved.join
            (Solved.join
              S1782.solved
              (Solved.join S1783.solved S1784.solved))
            (Solved.join
              S1785.solved
              (Solved.join S1786.solved S1787.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S1788.solved
              (Solved.join S1789.solved S1790.solved))
            (Solved.join
              S1791.solved
              (Solved.join S1792.solved S1793.solved)))
          (Solved.join
            (Solved.join
              S1794.solved
              (Solved.join S1795.solved S1796.solved))
            (Solved.join
              (Solved.join S1797.solved S1798.solved)
              (Solved.join S1799.solved S1800.solved)))))))

def block18_pages : Pages block18.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S1701.body_pages
              (Pages.join S1702.body_pages S1703.body_pages))
            (Pages.join
              S1704.body_pages
              (Pages.join S1705.body_pages S1706.body_pages)))
          (Pages.join
            (Pages.join
              S1707.body_pages
              (Pages.join S1708.body_pages S1709.body_pages))
            (Pages.join
              S1710.body_pages
              (Pages.join S1711.body_pages S1712.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S1713.body_pages
              (Pages.join S1714.body_pages S1715.body_pages))
            (Pages.join
              S1716.body_pages
              (Pages.join S1717.body_pages S1718.body_pages)))
          (Pages.join
            (Pages.join
              S1719.body_pages
              (Pages.join S1720.body_pages S1721.body_pages))
            (Pages.join
              (Pages.join S1722.body_pages S1723.body_pages)
              (Pages.join S1724.body_pages S1725.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S1726.body_pages
              (Pages.join S1727.body_pages S1728.body_pages))
            (Pages.join
              S1729.body_pages
              (Pages.join S1730.body_pages S1731.body_pages)))
          (Pages.join
            (Pages.join
              S1732.body_pages
              (Pages.join S1733.body_pages S1734.body_pages))
            (Pages.join
              S1735.body_pages
              (Pages.join S1736.body_pages S1737.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S1738.body_pages
              (Pages.join S1739.body_pages S1740.body_pages))
            (Pages.join
              S1741.body_pages
              (Pages.join S1742.body_pages S1743.body_pages)))
          (Pages.join
            (Pages.join
              S1744.body_pages
              (Pages.join S1745.body_pages S1746.body_pages))
            (Pages.join
              (Pages.join S1747.body_pages S1748.body_pages)
              (Pages.join S1749.body_pages S1750.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S1751.body_pages
              (Pages.join S1752.body_pages S1753.body_pages))
            (Pages.join
              S1754.body_pages
              (Pages.join S1755.body_pages S1756.body_pages)))
          (Pages.join
            (Pages.join
              S1757.body_pages
              (Pages.join S1758.body_pages S1759.body_pages))
            (Pages.join
              S1760.body_pages
              (Pages.join S1761.body_pages S1762.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S1763.body_pages
              (Pages.join S1764.body_pages S1765.body_pages))
            (Pages.join
              S1766.body_pages
              (Pages.join S1767.body_pages S1768.body_pages)))
          (Pages.join
            (Pages.join
              S1769.body_pages
              (Pages.join S1770.body_pages S1771.body_pages))
            (Pages.join
              (Pages.join S1772.body_pages S1773.body_pages)
              (Pages.join S1774.body_pages S1775.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S1776.body_pages
              (Pages.join S1777.body_pages S1778.body_pages))
            (Pages.join
              S1779.body_pages
              (Pages.join S1780.body_pages S1781.body_pages)))
          (Pages.join
            (Pages.join
              S1782.body_pages
              (Pages.join S1783.body_pages S1784.body_pages))
            (Pages.join
              S1785.body_pages
              (Pages.join S1786.body_pages S1787.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S1788.body_pages
              (Pages.join S1789.body_pages S1790.body_pages))
            (Pages.join
              S1791.body_pages
              (Pages.join S1792.body_pages S1793.body_pages)))
          (Pages.join
            (Pages.join
              S1794.body_pages
              (Pages.join S1795.body_pages S1796.body_pages))
            (Pages.join
              (Pages.join S1797.body_pages S1798.body_pages)
              (Pages.join S1799.body_pages S1800.body_pages)))))))

end Direct300.Proof.G18
